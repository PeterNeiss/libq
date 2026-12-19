module

public import Libq.ExpKernel

/-!
# Double-double sums and products

The arithmetic of the double-double tier (include/q/math/detail/dd.hpp): a value as the sum `hi + lo` of two doubles.
The sums `two_sum` and `fast_two_sum` lose nothing, with any rule for ties and down to the least double; `two_prod`
loses nothing above the subnormal range. From them the error of each operation, in every build.
-/

@[expose] public section

namespace Libq

/-! ## Multiples of a power of two -/

def Mult (e : ℤ) (x : ℝ) : Prop := ∃ m : ℤ, x = m * 2 ^ e

namespace Mult
variable {e f : ℤ} {x y : ℝ}

theorem add (hx : Mult e x) (hy : Mult e y) : Mult e (x + y) := by
  obtain ⟨m, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hy
  exact ⟨m + n, by push_cast; ring⟩

theorem neg (hx : Mult e x) : Mult e (-x) := by
  obtain ⟨m, rfl⟩ := hx
  exact ⟨-m, by push_cast; ring⟩

theorem sub (hx : Mult e x) (hy : Mult e y) : Mult e (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mono (hx : Mult e x) (h : f ≤ e) : Mult f x := by
  obtain ⟨m, rfl⟩ := hx
  refine ⟨m * 2 ^ (e - f).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

theorem mul (hx : Mult e x) (hy : Mult f y) : Mult (e + f) (x * y) := by
  obtain ⟨m, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hy
  exact ⟨m * n, by rw [zpow_add₀ (by norm_num)]; push_cast; ring⟩

theorem double (hx : Mult e x) (he : -1074 ≤ e) (h : |x| ≤ 2 ^ 53 * 2 ^ e) : IsDouble x := by
  obtain ⟨m, rfl⟩ := hx
  refine isDouble_of_le ?_ he
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)] at h
  have := le_of_mul_le_mul_right h (by positivity)
  rw [← Int.cast_abs] at this
  exact_mod_cast this

end Mult

theorem IsDouble.mult {x : ℝ} (h : IsDouble x) : ∃ e, -1074 ≤ e ∧ Mult e x ∧ |x| ≤ (2 ^ 53 - 1) * 2 ^ e := by
  obtain ⟨m, e, hm, he, rfl⟩ := h
  refine ⟨e, he, ⟨m, rfl⟩, ?_⟩
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  have : ((|m| : ℤ) : ℝ) ≤ ((2 ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : |m| ≤ 2 ^ 53 - 1)
  rw [Int.cast_abs] at this
  push_cast at this
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem IsDouble.mult_least {x : ℝ} (h : IsDouble x) : Mult (-1074) x := by
  obtain ⟨e, he, hx, -⟩ := h.mult
  exact hx.mono he

/-- A difference no larger than either operand is a double (Sterbenz). -/
theorem IsDouble.sub_of_le {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) (h₁ : |x - y| ≤ |x|) (h₂ : |x - y| ≤ |y|) :
    IsDouble (x - y) := by
  obtain ⟨e, he, mx, bx⟩ := hx.mult
  obtain ⟨f, hf, my, bye⟩ := hy.mult
  have p : ∀ g : ℤ, (2 ^ 53 - 1 : ℝ) * 2 ^ g ≤ 2 ^ 53 * 2 ^ g := fun g => by gcongr; norm_num
  rcases le_total e f with h | h
  · exact (mx.sub (my.mono h)).double he ((h₁.trans bx).trans (p e))
  · exact ((mx.mono h).sub my).double hf ((h₂.trans bye).trans (p f))

namespace Build
variable (b : Build)

theorem rnd_zero : b.rnd 0 = 0 := b.rnd_eq isDouble_zero

/-- A rounded multiple is exact, or a multiple of twice as much. -/
theorem rnd_mult {e : ℤ} {x : ℝ} (hx : Mult e x) (he : -1074 ≤ e) : b.rnd x = x ∨ Mult (e + 1) (b.rnd x) := by
  rcases le_or_gt |x| (2 ^ 53 * 2 ^ e) with h | h
  · exact .inl (b.rnd_eq (hx.double he h))
  · refine .inr ((b.rnd_double x).multiple_of ?_)
    have e₁ : (2 : ℝ) ^ (e + 1 + 52) = 2 ^ 53 * 2 ^ e := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    have d : IsDouble (2 ^ (e + 1 + 52)) := isDouble_zpow (by omega)
    rw [← e₁] at h
    rcases le_total 0 x with h₀ | h₀
    · rw [abs_of_nonneg h₀] at h
      have := b.rnd_mono h.le
      rw [b.rnd_eq d] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h₀] at h
      have := b.rnd_mono h.le
      rw [b.rnd_eq d, b.rnd_neg] at this
      exact this.trans (neg_le_abs _)

theorem rnd_mult' {e : ℤ} {x : ℝ} (hx : Mult e x) (he : -1074 ≤ e) : Mult e (b.rnd x) := by
  rcases b.rnd_mult hx he with h | h
  · rwa [h]
  · exact h.mono (by omega)

/-- What a sum of two doubles loses is a double. -/
theorem sum_err_double {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) : IsDouble (x + y - b.rnd (x + y)) := by
  obtain ⟨e, he, mx, bx⟩ := hx.mult
  obtain ⟨f, hf, my, bye⟩ := hy.mult
  have p : ∀ g : ℤ, (2 ^ 53 - 1 : ℝ) * 2 ^ g ≤ 2 ^ 53 * 2 ^ g := fun g => by gcongr; norm_num
  have n₁ := b.rnd_nearest (x + y) x hx
  have n₂ := b.rnd_nearest (x + y) y hy
  rw [show x - (x + y) = -y by ring, abs_neg] at n₁
  rw [show y - (x + y) = -x by ring, abs_neg] at n₂
  rw [abs_sub_comm] at n₁ n₂
  rcases le_total e f with h | h
  · have m := mx.add (my.mono h)
    exact (m.sub (b.rnd_mult' m he)).double he ((n₂.trans bx).trans (p e))
  · have m := (mx.mono h).add my
    exact (m.sub (b.rnd_mult' m hf)).double hf ((n₁.trans bye).trans (p f))

/-- In the normal range the error is within `U` of the rounded value as well. -/
theorem rnd_err_result {x : ℝ} (hx : 2 ^ (-1022 : ℤ) ≤ |x|) : |x - b.rnd x| ≤ U * |b.rnd x| := by
  have hx₀ : x ≠ 0 := fun h => by
    rw [h, abs_zero] at hx
    exact absurd hx (not_le.2 (by positivity))
  obtain ⟨k, hk, h₁, h₂⟩ := spacing x hx₀
  obtain ⟨d, h₃⟩ := round_spacing hk h₁
  have e₁ : (2 : ℝ) ^ (52 + k) = 2 ^ 52 * 2 ^ k := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have low : 2 ^ 52 * 2 ^ k ≤ |x| := by
    rcases h₂ with h₂ | rfl
    · exact h₂
    · refine le_trans (le_of_eq ?_) hx
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have dk : IsDouble (2 ^ (52 + k)) := isDouble_zpow (by omega)
  have low' : 2 ^ 52 * 2 ^ k ≤ |b.rnd x| := by
    rw [← e₁] at low ⊢
    rcases le_total 0 x with h₀ | h₀
    · rw [abs_of_nonneg h₀] at low
      have := b.rnd_mono low
      rw [b.rnd_eq dk] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h₀] at low
      have := b.rnd_mono low
      rw [b.rnd_eq dk, b.rnd_neg] at this
      exact this.trans (neg_le_abs _)
  rw [abs_sub_comm]
  refine ((b.rnd_nearest x _ d).trans h₃).trans ?_
  rw [U_val]; linarith

/-- A sum of two doubles rounds within `U` of itself and of its result, also in the subnormal range. -/
theorem sum_err {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) :
    |b.rnd (x + y) - (x + y)| ≤ U * |x + y| ∧ |x + y - b.rnd (x + y)| ≤ U * |b.rnd (x + y)| := by
  rcases le_total (2 ^ (-1022 : ℤ)) |x + y| with h | h
  · exact ⟨b.rnd_err_normal h, b.rnd_err_result h⟩
  · have d : IsDouble (x + y) := by
      refine (hx.mult_least.add hy.mult_least).double le_rfl (h.trans ?_)
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [b.rnd_eq d, sub_self, abs_zero]
    exact ⟨by have := U_pos; positivity, by have := U_pos; positivity⟩

end Build

/-! ## The operations -/

/-- `hilo`: the value `hi + lo`. -/
structure DD (α : Type) where
  hi : α
  lo : α
deriving Inhabited

def DD.val {α : Type} [Add α] (x : DD α) : α := x.hi + x.lo

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

def twoSum (x y : α) : DD α :=
  let s := b.rnd (x + y)
  let t := b.rnd (s - x)
  ⟨s, b.rnd (b.rnd (x - b.rnd (s - t)) + b.rnd (y - t))⟩

def fastTwoSum (x y : α) : DD α :=
  let s := b.rnd (x + y)
  ⟨s, b.rnd (y - b.rnd (s - x))⟩

def twoProd (x y : α) : DD α :=
  let p := b.rnd (x * y)
  ⟨p, b.rnd (x * y - p)⟩

def ddNeg (x : DD α) : DD α := ⟨-x.hi, -x.lo⟩

def ddAdd (x y : DD α) : DD α :=
  let s := b.twoSum x.hi y.hi
  let t := b.twoSum x.lo y.lo
  let s := b.fastTwoSum s.hi (b.rnd (s.lo + t.hi))
  b.fastTwoSum s.hi (b.rnd (s.lo + t.lo))

/-- `add(dd, double)`. -/
def ddAddOne (x : DD α) (y : α) : DD α :=
  let s := b.twoSum x.hi y
  b.fastTwoSum s.hi (b.rnd (s.lo + x.lo))

/-- `add_dominant`. -/
def ddAddBig (x y : DD α) : DD α :=
  let s := b.fastTwoSum x.hi y.hi
  b.fastTwoSum s.hi (b.rnd (s.lo + b.rnd (x.lo + y.lo)))

/-- `add_dominant(dd, double)`. -/
def ddAddBigOne (x : DD α) (y : α) : DD α :=
  let s := b.fastTwoSum x.hi y
  b.fastTwoSum s.hi (b.rnd (s.lo + x.lo))

/-- `add_positive`: any order of the operands. -/
def ddAddPos (x y : DD α) : DD α :=
  let s := b.twoSum x.hi y.hi
  b.fastTwoSum s.hi (b.rnd (s.lo + b.rnd (x.lo + y.lo)))

def ddMul (x y : DD α) : DD α :=
  let p := b.twoProd x.hi y.hi
  b.fastTwoSum p.hi (b.rnd (p.lo + b.rnd (b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi)))

/-- `mul(dd, double)`. -/
def ddMulOne (x : DD α) (y : α) : DD α :=
  let p := b.twoProd x.hi y
  b.fastTwoSum p.hi (b.rnd (p.lo + b.prod 22 x.lo y))

def ddSqr (x : DD α) : DD α :=
  let p := b.twoProd x.hi x.hi
  b.fastTwoSum p.hi (b.rnd (p.lo + b.prod 23 (b.rnd (2 * x.hi)) x.lo))

def ddDiv (x y : DD α) : DD α :=
  let inv := b.rnd (1 / y.hi)
  let q := b.rnd (x.hi * inv)
  let p := b.twoProd q y.hi
  let r := b.rnd (b.rnd (b.rnd (x.hi - p.hi) - p.lo) + b.rnd (x.lo - b.prod 24 q y.lo))
  b.fastTwoSum q (b.rnd (r * inv))

/-- `scale`: times `2^m`. -/
def ddScale (x : DD α) (m : ℤ) : DD α := ⟨b.rnd (x.hi * 2 ^ m), b.rnd (x.lo * 2 ^ m)⟩

end Machine

/-! ## The sums are exact -/

/-- What every operation leaves: two doubles, the second within half a last bit of the first. -/
structure DD.Ok (x : DD ℝ) : Prop where
  hi : IsDouble x.hi
  lo : IsDouble x.lo
  small : |x.lo| ≤ U * |x.hi|

/-- Where `fast_two_sum(x, y)` is exact: a first operand at least as large, or 0, or both so small that no sum rounds, or
a first operand that has no bit below the second's last ones, whatever its size. -/
def Leads (x y : ℝ) : Prop := |y| ≤ |x| ∨ x = 0 ∨ (|x| ≤ 2 ^ (-1024 : ℤ) ∧ |y| ≤ 2 ^ (-1024 : ℤ))
  ∨ ∃ e, -1074 ≤ e ∧ Mult (e + 1) x ∧ Mult e y ∧ |y| ≤ 2 ^ 53 * 2 ^ e

namespace Build
variable (b : Build)

theorem sum_exact_tiny {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) (h₁ : |x| ≤ 2 ^ (-1023 : ℤ))
    (h₂ : |y| ≤ 2 ^ (-1023 : ℤ)) : IsDouble (x + y) := by
  refine (hx.mult_least.add hy.mult_least).double le_rfl ((abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← two_mul, ← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem sub_exact_of_mult {x y : ℝ} {e : ℤ} (hx : IsDouble x) (hy : IsDouble y) (he : -1074 ≤ e) (mx : Mult (e + 1) x)
    (my : Mult e y) (h : |y| ≤ 2 ^ 53 * 2 ^ e) : IsDouble (b.rnd (x + y) - x) := by
  have n₁ := b.rnd_nearest (x + y) x hx
  rw [show x - (x + y) = -y by ring, abs_neg] at n₁
  rcases b.rnd_mult ((mx.mono (by omega)).add my) he with h₁ | h₁
  · rw [h₁]; simpa using hy
  · refine (h₁.sub mx).double (by omega) ?_
    have e₁ : (2 : ℝ) ^ (e + 1) = 2 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
    rw [show b.rnd (x + y) - x = (b.rnd (x + y) - (x + y)) + y by ring, e₁]
    refine (abs_add_le _ _).trans ?_
    linarith

/-- The first difference of `fast_two_sum` is exact. -/
theorem sub_exact {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) (h : |y| ≤ |x|) : IsDouble (b.rnd (x + y) - x) := by
  obtain ⟨e, he, mx, bx⟩ := hx.mult
  obtain ⟨f, hf, my, bye⟩ := hy.mult
  have n₁ := b.rnd_nearest (x + y) x hx
  rw [show x - (x + y) = -y by ring, abs_neg] at n₁
  have split : b.rnd (x + y) - x = (b.rnd (x + y) - (x + y)) + y := by ring
  rcases lt_or_ge f e with hfe | hfe
  · exact b.sub_exact_of_mult hx hy hf (mx.mono (by omega)) my (bye.trans (by gcongr; norm_num))
  · have m := mx.add (my.mono hfe)
    have pe : (0 : ℝ) < 2 ^ e := by positivity
    -- the sum is exact, or a neighbour at distance 2^e is a double
    have near : |b.rnd (x + y) - (x + y)| ≤ 2 ^ e := by
      obtain ⟨k, hk⟩ := m
      have hk' : |k| ≤ 2 ^ 54 - 2 := by
        have : |(k : ℝ) * 2 ^ e| ≤ (2 ^ 54 - 2) * 2 ^ e := by
          rw [← hk]; refine (abs_add_le _ _).trans ?_; linarith
        rw [abs_mul, abs_of_pos pe] at this
        have := le_of_mul_le_mul_right this pe
        rw [← Int.cast_abs] at this
        exact_mod_cast this
      have twice : ∀ j : ℤ, |j| ≤ 2 ^ 53 → IsDouble (((2 * j : ℤ) : ℝ) * 2 ^ e) := fun j hj => by
        have := isDouble_of_le hj (by omega : -1074 ≤ e + 1)
        rw [zpow_add₀ (by norm_num)] at this
        convert this using 1; push_cast; ring
      rw [abs_le] at hk'
      rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
      · have d := twice j (by rw [abs_le]; omega)
        rw [← hj, ← hk] at d
        rw [b.rnd_eq d]; simpa using pe.le
      · have d := twice j (by rw [abs_le]; omega)
        refine (b.rnd_nearest _ _ d).trans (le_of_eq ?_)
        rw [hk, hj]; push_cast
        rw [show (2 * (j : ℝ)) * 2 ^ e - (2 * j + 1) * 2 ^ e = -2 ^ e by ring, abs_neg, abs_of_pos pe]
    refine ((b.rnd_mult' m he).sub mx).double he ?_
    rw [split]
    refine (abs_add_le _ _).trans ?_
    linarith

/-- **`fast_two_sum` is exact.** -/
theorem fastTwoSum_spec {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) (h : Leads x y) :
    (b.fastTwoSum x y).Ok ∧ (b.fastTwoSum x y).val = x + y ∧ (b.fastTwoSum x y).hi = b.rnd (x + y) := by
  have d : IsDouble (b.rnd (x + y) - x) := by
    rcases h with h | rfl | ⟨h₁, h₂⟩ | ⟨e, he, mx, my, h⟩
    · exact b.sub_exact hx hy h
    · simpa using b.rnd_double _
    · have up : (2 : ℝ) ^ (-1024 : ℤ) ≤ 2 ^ (-1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [b.rnd_eq (sum_exact_tiny hx hy (h₁.trans up) (h₂.trans up))]
      simpa using hy
    · exact b.sub_exact_of_mult hx hy he mx my h
  have e₁ : y - (b.rnd (x + y) - x) = x + y - b.rnd (x + y) := by ring
  have e₂ : (b.fastTwoSum x y).lo = x + y - b.rnd (x + y) := by
    unfold Machine.fastTwoSum; dsimp only
    rw [b.rnd_eq d, e₁, b.rnd_eq (b.sum_err_double hx hy)]
  refine ⟨⟨b.rnd_double _, ?_, ?_⟩, ?_, rfl⟩
  · rw [e₂]; exact b.sum_err_double hx hy
  · rw [e₂]; exact (b.sum_err hx hy).2
  · rw [DD.val, e₂]; unfold Machine.fastTwoSum; dsimp only; ring

/-- No double is nearer the value than the high part. -/
def _root_.Libq.DD.Nearest (x : DD ℝ) : Prop := ∀ d, IsDouble d → |x.lo| ≤ |d - x.val|

theorem fastTwoSum_nearest {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) (h : Leads x y) : (b.fastTwoSum x y).Nearest := fun d hd => by
  obtain ⟨-, v, e⟩ := b.fastTwoSum_spec hx hy h
  have l : (b.fastTwoSum x y).lo = -(b.rnd (x + y) - (x + y)) := by unfold DD.val at v; rw [← e]; linarith
  rw [l, abs_neg, v]; exact b.rnd_nearest _ d hd

/-- **`two_sum` is exact.** -/
theorem twoSum_spec {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) :
    (b.twoSum x y).Ok ∧ (b.twoSum x y).val = x + y ∧ (b.twoSum x y).hi = b.rnd (x + y) := by
  set s := b.rnd (x + y) with hs
  set t := b.rnd (s - x) with ht
  have ds : IsDouble s := b.rnd_double _
  have dt : IsDouble t := b.rnd_double _
  -- the three differences are exact
  have key : IsDouble (s - t) ∧ IsDouble (x - (s - t)) ∧ IsDouble (y - t) := by
    have U₀ := U_val
    rcases le_total |y| |x| with h | h
    · have d := b.sub_exact hx hy h
      rw [← hs] at d
      have e : t = s - x := b.rnd_eq d
      rw [e, show s - (s - x) = x by ring, show y - (s - x) = x + y - s by ring, sub_self]
      exact ⟨hx, isDouble_zero, b.sum_err_double hx hy⟩
    · rcases le_or_gt |x| |s| with h' | h'
      · have d := b.sub_exact ds hx.neg (by rwa [abs_neg])
        rw [← sub_eq_add_neg, ← ht] at d
        have l := b.sum_err_double ds hx.neg
        rw [← sub_eq_add_neg, ← ht] at l
        have d' : IsDouble (s - t) := by have := d.neg; rwa [neg_sub] at this
        refine ⟨d', ?_, ?_⟩
        · have := l.neg; convert this using 1; ring
        · -- t is y to a few last bits
          have e₁ := (b.sum_err hx hy).1
          rw [← hs] at e₁
          have e₂ := (b.sum_err ds hx.neg).1
          rw [← sub_eq_add_neg, ← ht] at e₂
          have s₁ := abs_add_le x y
          have s₂ : |s - x| ≤ |s - (x + y)| + |y| := by
            calc |s - x| = |(s - (x + y)) + y| := by congr 1; ring
              _ ≤ _ := abs_add_le _ _
          have near : |t - y| ≤ 1 / 4 * |y| := by
            calc |t - y| = |(t - (s - x)) + (s - (x + y))| := by congr 1; ring
              _ ≤ |t - (s - x)| + |s - (x + y)| := abs_add_le _ _
              _ ≤ _ := by rw [U₀] at *; linarith [abs_nonneg y]
          have big : |y| ≤ |t| + |t - y| := by
            calc |y| = |t - (t - y)| := by congr 1; ring
              _ ≤ _ := abs_sub _ _
          refine hy.sub_of_le dt ?_ ?_ <;> rw [abs_sub_comm] <;> linarith [abs_nonneg y]
      · -- the sum is below x: it cancels exactly
        have small : |x + y| ≤ |x| := by
          by_contra hc
          push Not at hc
          rcases le_total 0 (x + y) with h₀ | h₀
          · rw [abs_of_nonneg h₀] at hc
            have := b.rnd_mono hc.le
            rw [b.rnd_eq hx.abs, ← hs] at this
            linarith [le_abs_self s]
          · rw [abs_of_nonpos h₀] at hc
            have := b.rnd_mono hc.le
            rw [b.rnd_eq hx.abs, b.rnd_neg, ← hs] at this
            linarith [neg_le_abs s]
        have d : IsDouble (x + y) := by
          have := hx.sub_of_le hy.neg (by rwa [sub_neg_eq_add]) (by rw [sub_neg_eq_add, abs_neg]; exact small.trans h)
          rwa [sub_neg_eq_add] at this
        have e : s = x + y := b.rnd_eq d
        have e' : t = y := by rw [ht, e, show x + y - x = y by ring]; exact b.rnd_eq hy
        rw [e', e, show x + y - y = x by ring, sub_self, sub_self]
        exact ⟨hx, isDouble_zero, isDouble_zero⟩
  obtain ⟨k₁, k₂, k₃⟩ := key
  have e₁ : x - (s - t) + (y - t) = x + y - s := by ring
  have e₂ : (b.twoSum x y).lo = x + y - s := by
    unfold Machine.twoSum; dsimp only
    rw [← hs, ← ht, b.rnd_eq k₁, b.rnd_eq k₂, b.rnd_eq k₃, e₁, hs, b.rnd_eq (b.sum_err_double hx hy)]
  refine ⟨⟨ds, ?_, ?_⟩, ?_, rfl⟩
  · rw [e₂]; exact b.sum_err_double hx hy
  · rw [e₂]; exact (b.sum_err hx hy).2
  · rw [DD.val, e₂]; unfold Machine.twoSum; dsimp only; ring

/-- **`two_prod` is exact** but for the subnormal range. -/
theorem twoProd_spec {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) :
    IsDouble (b.twoProd x y).hi ∧ IsDouble (b.twoProd x y).lo ∧ |(b.twoProd x y).val - x * y| ≤ η
      ∧ |(b.twoProd x y).hi - x * y| ≤ U * |x * y| + η ∧ |(b.twoProd x y).lo| ≤ U * |x * y| + 2 * η := by
  have he := b.rnd_err (x * y)
  set p := b.rnd (x * y) with hp
  have hη := η_pos
  have low : |b.rnd (x * y - p) - (x * y - p)| ≤ η := by
    obtain ⟨e, he₀, mx, bx⟩ := hx.mult
    obtain ⟨f, hf₀, my, bye⟩ := hy.mult
    have m := mx.mul my
    have pe : (0 : ℝ) < 2 ^ e := by positivity
    have pf : (0 : ℝ) < 2 ^ f := by positivity
    have size : |x * y| ≤ 2 ^ 53 * 2 ^ 53 * 2 ^ (e + f) := by
      rw [abs_mul, zpow_add₀ (by norm_num)]
      calc |x| * |y| ≤ (2 ^ 53 * 2 ^ e) * (2 ^ 53 * 2 ^ f) := by
            gcongr
            · exact bx.trans (by gcongr; norm_num)
            · exact bye.trans (by gcongr; norm_num)
        _ = _ := by ring
    rcases le_or_gt (-1074) (e + f) with h | h
    · -- the rest is a multiple of 2^(e+f), below 2^53 of them
      have d : IsDouble (x * y - p) := by
        refine (m.sub (b.rnd_mult' m h)).double h ?_
        rw [abs_sub_comm]
        rcases le_total (2 ^ (-1022 : ℤ)) |x * y| with hn | hn
        · refine (b.rnd_err_normal hn).trans ?_
          have : U * |x * y| ≤ U * (2 ^ 53 * 2 ^ 53 * 2 ^ (e + f)) := by have := U_pos; gcongr
          refine this.trans (le_of_eq ?_)
          rw [U_val]; ring
        · have : IsDouble (x * y) := by
            refine m.double h (hn.trans ?_)
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
          rw [b.rnd_eq this, sub_self, abs_zero]; positivity
      rw [b.rnd_eq d]; simpa using hη.le
    · -- a product far below the normal range: the rest rounds at the least spacing
      have hs : |x * y - p| < 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
        rw [abs_sub_comm]
        refine lt_of_le_of_lt he ?_
        have h₁ : (2 : ℝ) ^ (e + f) ≤ 2 ^ (-1075 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h₂ : U * |x * y| ≤ 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
          calc _ ≤ U * (2 ^ 53 * 2 ^ 53 * 2 ^ (-1075 : ℤ)) := by
                have := U_pos; gcongr; exact size.trans (by gcongr)
            _ = _ := by rw [U_val]; ring
        have h₃ : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
          rw [← zpow_one_add₀ (by norm_num)]; norm_num
        have h₄ : (0 : ℝ) < 2 ^ (-1075 : ℤ) := by positivity
        rw [h₃, η]; linarith
      obtain ⟨d, h₄⟩ := round_spacing le_rfl hs
      refine ((b.rnd_nearest _ _ d).trans h₄).trans (le_of_eq ?_)
      rw [η, show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  refine ⟨b.rnd_double _, b.rnd_double _, ?_, he, ?_⟩
  · unfold DD.val Machine.twoProd; dsimp only; rw [← hp]
    convert low using 2; ring
  · unfold Machine.twoProd; dsimp only; rw [← hp]
    calc _ = |(b.rnd (x * y - p) - (x * y - p)) - (p - x * y)| := by congr 1; ring
      _ ≤ |b.rnd (x * y - p) - (x * y - p)| + |p - x * y| := abs_sub _ _
      _ ≤ _ := by linarith


/-! ## The error of each operation -/

/-- Far below everything, and far above `η`: where the two parts of a sum meet the subnormal range. -/
noncomputable def slack : ℝ := 2 ^ (-1045 : ℤ)

theorem slack_pos : 0 < slack := by unfold slack; positivity

theorem leads_of {x y : ℝ} (h : |y| ≤ 1 / 4 * |x| + slack) : Leads x y := by
  have e : (2 : ℝ) ^ (-1024 : ℤ) = slack * 2097152 := by
    rw [slack, show (2097152 : ℝ) = 2 ^ (21 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  have p := slack_pos
  rcases le_total (2 * slack) |x| with h' | h'
  · exact .inl (by linarith)
  · exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))

/-- The last case of `Leads`, from a common spacing. -/
theorem leads_of_mult {x y : ℝ} {k : ℤ} (hk : -1073 ≤ k) (mx : Mult k x) (hy : IsDouble y) (h : |y| ≤ 2 ^ 52 * 2 ^ k) :
    Leads x y := by
  obtain ⟨e, he, my, bye⟩ := hy.mult
  rcases lt_or_ge e k with hek | hek
  · exact .inr (.inr (.inr ⟨e, he, mx.mono (by omega), my, bye.trans (by gcongr; norm_num)⟩))
  · refine .inr (.inr (.inr ⟨k - 1, by omega, mx.mono (by omega), my.mono (by omega), h.trans (le_of_eq ?_)⟩))
    rw [zpow_sub_one₀ (by norm_num)]; ring

theorem η_le_slack : 1000000 * η ≤ slack := by
  calc 1000000 * η ≤ 2 ^ (20 : ℤ) * 2 ^ (-1075 : ℤ) := by unfold η; gcongr; norm_num
    _ = 2 ^ (-1055 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end Build

namespace DD.Ok
variable {x : DD ℝ}

theorem val_le (h : x.Ok) : |x.val| ≤ (1 + U) * |x.hi| := by
  have := abs_add_le x.hi x.lo
  have := h.small
  unfold DD.val; linarith

theorem hi_le (h : x.Ok) : |x.hi| ≤ (1 + 2 * U) * |x.val| := by
  have h₁ : |x.hi| ≤ |x.val| + |x.lo| := by
    calc |x.hi| = |x.val - x.lo| := by unfold DD.val; congr 1; ring
      _ ≤ _ := abs_sub _ _
  have := h.small
  have := abs_nonneg x.hi
  rw [U_val] at *; linarith

theorem lo_le (h : x.Ok) : |x.lo| ≤ 1.001 * U * |x.val| := by
  have := h.small
  have := h.hi_le
  have := abs_nonneg x.val
  rw [U_val] at *; linarith

theorem hi_near (h : x.Ok) : |x.hi - x.val| ≤ 1.001 * U * |x.val| := by
  have := h.lo_le
  rwa [show x.hi - x.val = -x.lo by unfold DD.val; ring, abs_neg]

theorem neg (h : x.Ok) : (Machine.ddNeg x).Ok :=
  ⟨h.hi.neg, h.lo.neg, by simpa [Machine.ddNeg] using h.small⟩

end DD.Ok

/-- A double as a double-double. -/
def DD.of {α : Type} [Zero α] (x : α) : DD α := ⟨x, 0⟩

theorem DD.Ok.of {x : ℝ} (h : IsDouble x) : (DD.of x).Ok :=
  ⟨h, isDouble_zero, by simpa [DD.of] using mul_nonneg U_pos.le (abs_nonneg x)⟩

namespace Build
variable (b : Build)

/-- A last step `fast_two_sum(hi, rnd lo)`: one more rounding. -/
theorem fastTwoSum_rnd {x y : ℝ} (hx : IsDouble x) (h : Leads x (b.rnd y)) :
    (b.fastTwoSum x (b.rnd y)).Ok ∧ (b.fastTwoSum x (b.rnd y)).val = x + b.rnd y := by
  obtain ⟨h₁, h₂, -⟩ := b.fastTwoSum_spec hx (b.rnd_double y) h
  exact ⟨h₁, h₂⟩

/-- `add`, where the high parts do not cancel far: an exact last sum, within `3·U²` of the operands. -/
theorem ddAdd_form {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (hc : |x.hi| + |y.hi| ≤ 1000 * |x.hi + y.hi| + slack) :
    ∃ X Y, IsDouble X ∧ IsDouble Y ∧ Leads X Y ∧ b.ddAdd x y = b.fastTwoSum X Y
      ∧ |X + Y - (x.val + y.val)| ≤ 3.01 * (U * U) * (|x.hi| + |y.hi|) := by
  have small := slack_pos
  have hU := U_val
  obtain ⟨s₁, s₂, s₃⟩ := b.twoSum_spec hx.hi hy.hi
  obtain ⟨t₁, t₂, t₃⟩ := b.twoSum_spec hx.lo hy.lo
  have x₁ := hx.small
  have y₁ := hy.small
  have e₁ := (b.sum_err hx.hi hy.hi).1
  have e₂ := (b.sum_err hx.lo hy.lo).1
  rw [← s₃] at e₁
  rw [← t₃] at e₂
  unfold Machine.ddAdd
  dsimp only
  set s := b.twoSum x.hi y.hi
  set t := b.twoSum x.lo y.lo
  have a₀ := abs_add_le x.hi y.hi
  have a₁ := abs_add_le x.lo y.lo
  have s₄ := abs_sub_abs_le_abs_sub (x.hi + y.hi) s.hi
  have s₅ := abs_sub_abs_le_abs_sub s.hi (x.hi + y.hi)
  have t₄ := abs_sub_abs_le_abs_sub t.hi (x.lo + y.lo)
  rw [abs_sub_comm] at s₄
  have s₆ := s₁.small
  have t₅ := t₁.small
  have c₁ := (b.sum_err s₁.lo t₁.hi).1
  have c₂ := abs_add_le s.lo t.hi
  have c₃ := abs_sub_abs_le_abs_sub (b.rnd (s.lo + t.hi)) (s.lo + t.hi)
  have S₀ : 0 ≤ |x.hi| + |y.hi| := by positivity
  have l₁ : Leads s.hi (b.rnd (s.lo + t.hi)) := leads_of (by rw [hU] at *; linarith)
  obtain ⟨v₁, v₂⟩ := b.fastTwoSum_rnd s₁.hi l₁
  have v₃ := (b.fastTwoSum_spec s₁.hi (b.rnd_double (s.lo + t.hi)) l₁).2.2
  have g₁ := (b.sum_err s₁.hi (b.rnd_double (s.lo + t.hi))).1
  rw [← v₃] at g₁
  set v := b.fastTwoSum s.hi (b.rnd (s.lo + t.hi))
  have g₂ := abs_sub_abs_le_abs_sub (s.hi + b.rnd (s.lo + t.hi)) v.hi
  have g₃ := abs_sub_abs_le_abs_sub v.hi (s.hi + b.rnd (s.lo + t.hi))
  rw [abs_sub_comm] at g₂
  have g₄ := abs_add_le s.hi (b.rnd (s.lo + t.hi))
  have g₅ : |s.hi| ≤ |s.hi + b.rnd (s.lo + t.hi)| + |b.rnd (s.lo + t.hi)| := by
    calc |s.hi| = |(s.hi + b.rnd (s.lo + t.hi)) - b.rnd (s.lo + t.hi)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have v₄ := v₁.small
  have w₁ := (b.sum_err v₁.lo t₁.lo).1
  have w₂ := abs_add_le v.lo t.lo
  have w₃ := abs_sub_abs_le_abs_sub (b.rnd (v.lo + t.lo)) (v.lo + t.lo)
  have l₂ : Leads v.hi (b.rnd (v.lo + t.lo)) := leads_of (by rw [hU] at *; linarith)
  refine ⟨_, _, v₁.hi, b.rnd_double _, l₂, rfl, ?_⟩
  have split : v.hi + b.rnd (v.lo + t.lo) - (x.val + y.val)
      = (b.rnd (v.lo + t.lo) - (v.lo + t.lo)) + (b.rnd (s.lo + t.hi) - (s.lo + t.hi)) := by
    unfold DD.val at *; linarith
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [hU] at *; linarith

theorem ddAdd_err {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (hc : |x.hi| + |y.hi| ≤ 1000 * |x.hi + y.hi| + slack) :
    (b.ddAdd x y).Ok ∧ |(b.ddAdd x y).val - (x.val + y.val)| ≤ 3.01 * (U * U) * (|x.hi| + |y.hi|) := by
  obtain ⟨X, Y, h₁, h₂, h₃, h₄, h₅⟩ := b.ddAdd_form hx hy hc
  obtain ⟨s₁, s₂, -⟩ := b.fastTwoSum_spec h₁ h₂ h₃
  rw [h₄, s₂]; exact ⟨s₁, h₅⟩

/-- `add(dd, double)`, where the high parts do not cancel far. -/
theorem ddAddOne_err {x : DD ℝ} {y : ℝ} (hx : x.Ok) (hy : IsDouble y) (hc : |x.hi| + |y| ≤ 1000 * |x.hi + y| + slack) :
    (b.ddAddOne x y).Ok ∧ |(b.ddAddOne x y).val - (x.val + y)| ≤ 2.01 * (U * U) * (|x.hi| + |y|) := by
  have small := slack_pos
  have hU := U_val
  obtain ⟨s₁, s₂, s₃⟩ := b.twoSum_spec hx.hi hy
  have x₁ := hx.small
  have e₁ := (b.sum_err hx.hi hy).1
  rw [← s₃] at e₁
  unfold Machine.ddAddOne
  dsimp only
  set s := b.twoSum x.hi y
  have a₀ := abs_add_le x.hi y
  have s₄ := abs_sub_abs_le_abs_sub (x.hi + y) s.hi
  have s₅ := abs_sub_abs_le_abs_sub s.hi (x.hi + y)
  rw [abs_sub_comm] at s₄
  have s₆ := s₁.small
  have c₁ := (b.sum_err s₁.lo hx.lo).1
  have c₂ := abs_add_le s.lo x.lo
  have c₃ := abs_sub_abs_le_abs_sub (b.rnd (s.lo + x.lo)) (s.lo + x.lo)
  have p₁ := abs_nonneg x.hi
  have p₂ := abs_nonneg y
  obtain ⟨r₁, r₂⟩ := b.fastTwoSum_rnd s₁.hi (leads_of (by rw [hU] at *; linarith) : Leads s.hi (b.rnd (s.lo + x.lo)))
  refine ⟨r₁, ?_⟩
  rw [r₂]
  have split : s.hi + b.rnd (s.lo + x.lo) - (x.val + y) = b.rnd (s.lo + x.lo) - (s.lo + x.lo) := by
    unfold DD.val at *; linarith
  rw [split]
  rw [hU] at *; linarith

/-- `add(dd, double)` where the high parts cancel: exact. -/
theorem ddAddOne_cancel {x : DD ℝ} {y : ℝ} (hx : x.Ok) (hy : IsDouble y) (x₁ : 1 / 4 ≤ |x.hi|) (x₂ : |x.hi| ≤ 4) (y₁ : 1 / 4 ≤ |y|)
    (h₁ : |x.hi + y| ≤ |x.hi|) (h₂ : |x.hi + y| ≤ |y|) : (b.ddAddOne x y).Ok ∧ (b.ddAddOne x y).val = x.val + y := by
  obtain ⟨-, s₂, s₃⟩ := b.twoSum_spec hx.hi hy
  have d : IsDouble (x.hi + y) := by
    rw [← sub_neg_eq_add] at h₁ h₂ ⊢; exact hx.hi.sub_of_le hy.neg h₁ (by rwa [abs_neg])
  have hi : (b.twoSum x.hi y).hi = x.hi + y := by rw [s₃, b.rnd_eq d]
  have lo : (b.twoSum x.hi y).lo = 0 := by unfold DD.val at s₂; linarith
  have quarter : (2 : ℝ) ^ ((-54 : ℤ) + 52) = 1 / 4 := by norm_num
  have m : Mult (-54) (x.hi + y) := Mult.add (hx.hi.multiple_of (by rw [quarter]; exact x₁)) (hy.multiple_of (by rw [quarter]; exact y₁))
  have l : Leads (x.hi + y) x.lo := leads_of_mult (by norm_num) m hx.lo (by
    have := hx.small; rw [U_val] at this; norm_num; linarith)
  unfold Machine.ddAddOne
  dsimp only
  rw [hi, lo, zero_add, b.rnd_eq hx.lo]
  obtain ⟨r₁, r₂, -⟩ := b.fastTwoSum_spec d hx.lo l
  exact ⟨r₁, by rw [r₂]; unfold DD.val; ring⟩

/-- `add` where the high parts cancel: one rounding, of the lowest parts alone. -/
theorem ddAdd_cancel {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (x₁ : 1 / 4 ≤ |x.hi|) (x₂ : |x.hi| ≤ 4) (y₁ : 1 / 4 ≤ |y.hi|)
    (y₂ : |y.hi| ≤ 4) (h₁ : |x.hi + y.hi| ≤ |x.hi|) (h₂ : |x.hi + y.hi| ≤ |y.hi|) :
    ∃ X Y, IsDouble X ∧ IsDouble Y ∧ Leads X Y ∧ b.ddAdd x y = b.fastTwoSum X Y
      ∧ |X + Y - (x.val + y.val)| ≤ 1.01 * (U * U) * |x.hi + y.hi| + U * U * U * 17 := by
  have hU := U_val
  obtain ⟨-, s₂, s₃⟩ := b.twoSum_spec hx.hi hy.hi
  have d : IsDouble (x.hi + y.hi) := by
    rw [← sub_neg_eq_add] at h₁ h₂ ⊢; exact hx.hi.sub_of_le hy.hi.neg h₁ (by rwa [abs_neg])
  have hi : (b.twoSum x.hi y.hi).hi = x.hi + y.hi := by rw [s₃, b.rnd_eq d]
  have lo : (b.twoSum x.hi y.hi).lo = 0 := by unfold DD.val at s₂; linarith
  have quarter : (2 : ℝ) ^ ((-54 : ℤ) + 52) = 1 / 4 := by norm_num
  have m : Mult (-54) (x.hi + y.hi) :=
    Mult.add (hx.hi.multiple_of (by rw [quarter]; exact x₁)) (hy.hi.multiple_of (by rw [quarter]; exact y₁))
  obtain ⟨t₁, t₂, t₃⟩ := b.twoSum_spec hx.lo hy.lo
  have e₂ := (b.sum_err hx.lo hy.lo).1
  rw [← t₃] at e₂
  unfold Machine.ddAdd
  dsimp only
  rw [hi, lo, zero_add, b.rnd_eq t₁.hi]
  set t := b.twoSum x.lo y.lo
  set s := x.hi + y.hi
  have x₃ := hx.small
  have y₃ := hy.small
  have t₄ : |t.hi| ≤ 8.001 * U := by
    have := abs_add_le x.lo y.lo
    have := abs_sub_abs_le_abs_sub t.hi (x.lo + y.lo)
    rw [hU] at *; linarith
  have t₅ := t₁.small
  have l : Leads s t.hi := leads_of_mult (by norm_num) m t₁.hi (t₄.trans (by rw [hU]; norm_num))
  obtain ⟨v₁, v₂, v₃⟩ := b.fastTwoSum_spec d t₁.hi l
  have g := (b.sum_err d t₁.hi).1
  have g' := (b.sum_err d t₁.hi).2
  rw [← v₃] at g g'
  have v₄ := v₁.small
  set v := b.fastTwoSum s t.hi
  have w₁ := (b.sum_err v₁.lo t₁.lo).1
  have w₂ := abs_add_le v.lo t.lo
  have w₃ := abs_sub_abs_le_abs_sub (b.rnd (v.lo + t.lo)) (v.lo + t.lo)
  -- the last sum: its first operand is far larger, or a multiple of all that the second can hold
  have l₂ : Leads v.hi (b.rnd (v.lo + t.lo)) := by
    obtain ⟨e, he, me, be⟩ := t₁.hi.mult
    set f := min e (-54) with hf
    have F₀ : (0 : ℝ) < 2 ^ f := by positivity
    have f₀ : -1074 ≤ f := by omega
    have tl : |t.lo| ≤ 2 ^ f := by
      rcases min_choice e (-54) with h | h
      · rw [hf, h]
        calc _ ≤ U * ((2 ^ 53 - 1) * 2 ^ e) := t₅.trans (by have := U_pos; gcongr)
          _ ≤ _ := by have : (0 : ℝ) < 2 ^ e := by positivity
                      rw [hU]; linarith
      · rw [hf, h]
        calc _ ≤ U * (8.001 * U) := t₅.trans (by have := U_pos; gcongr)
          _ ≤ _ := by rw [hU]; norm_num
    have mv : Mult f (s + t.hi) := (m.mono (by omega)).add (me.mono (by omega))
    rcases le_or_gt (4 * 2 ^ f) |v.hi| with h | h
    · exact .inl (by rw [hU] at *; linarith)
    · have small : |s + t.hi| ≤ 5 * 2 ^ f := by
        have := abs_sub_abs_le_abs_sub (s + t.hi) v.hi
        rw [hU] at g'; linarith
      have dv : IsDouble (s + t.hi) := mv.double f₀ (small.trans (by gcongr; norm_num))
      have vh : v.hi = s + t.hi := by rw [v₃, b.rnd_eq dv]
      have vl : v.lo = 0 := by unfold DD.val at v₂; linarith
      rw [vl, zero_add, b.rnd_eq t₁.lo]
      obtain ⟨n, hn⟩ := mv
      rcases eq_or_ne n 0 with rfl | n₀
      · exact .inr (.inl (by rw [vh, hn]; simp))
      · refine .inl (tl.trans ?_)
        have : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n₀
        rw [vh, hn, abs_mul, abs_of_pos F₀]
        exact le_mul_of_one_le_left F₀.le this
  refine ⟨_, _, v₁.hi, b.rnd_double _, l₂, rfl, ?_⟩
  have split : v.hi + b.rnd (v.lo + t.lo) - (x.val + y.val) = b.rnd (v.lo + t.lo) - (v.lo + t.lo) := by
    unfold DD.val at *; linarith
  rw [split]
  have v₅ := abs_sub_abs_le_abs_sub v.hi (s + t.hi)
  have v₆ := abs_add_le s t.hi
  have := abs_nonneg s
  rw [hU] at *; linarith

/-- The last sum of `add_dominant` and `add_positive`, from the exact sum `s` of the high parts. -/
theorem addHigh_form {x y s : DD ℝ} (hx : x.Ok) (hy : y.Ok) (s₁ : s.Ok) (s₂ : s.val = x.hi + y.hi) (s₃ : s.hi = b.rnd (x.hi + y.hi))
    (hc : |x.hi| + |y.hi| ≤ 1000 * |x.hi + y.hi| + slack) :
    Leads s.hi (b.rnd (s.lo + b.rnd (x.lo + y.lo)))
      ∧ |s.hi + b.rnd (s.lo + b.rnd (x.lo + y.lo)) - (x.val + y.val)| ≤ 3.01 * (U * U) * (|x.hi| + |y.hi|) := by
  have small := slack_pos
  have hU := U_val
  have x₁ := hx.small
  have y₁ := hy.small
  have e₁ := (b.sum_err hx.hi hy.hi).1
  rw [← s₃] at e₁
  have a₀ := abs_add_le x.hi y.hi
  have s₄ := abs_sub_abs_le_abs_sub (x.hi + y.hi) s.hi
  have s₅ := abs_sub_abs_le_abs_sub s.hi (x.hi + y.hi)
  rw [abs_sub_comm] at s₄
  have s₆ := s₁.small
  have t₁ := (b.sum_err hx.lo hy.lo).1
  have t₂ := abs_add_le x.lo y.lo
  have t₃ := abs_sub_abs_le_abs_sub (b.rnd (x.lo + y.lo)) (x.lo + y.lo)
  have c₁ := (b.sum_err s₁.lo (b.rnd_double (x.lo + y.lo))).1
  have c₂ := abs_add_le s.lo (b.rnd (x.lo + y.lo))
  have c₃ := abs_sub_abs_le_abs_sub (b.rnd (s.lo + b.rnd (x.lo + y.lo))) (s.lo + b.rnd (x.lo + y.lo))
  have p₁ := abs_nonneg x.hi
  have p₂ := abs_nonneg y.hi
  refine ⟨leads_of (by rw [hU] at *; linarith), ?_⟩
  have split : s.hi + b.rnd (s.lo + b.rnd (x.lo + y.lo)) - (x.val + y.val)
      = (b.rnd (s.lo + b.rnd (x.lo + y.lo)) - (s.lo + b.rnd (x.lo + y.lo))) + (b.rnd (x.lo + y.lo) - (x.lo + y.lo)) := by
    unfold DD.val at *; linarith
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [hU] at *; linarith

/-- `add_dominant`: an exact last sum, within `3·U²` of the operands. -/
theorem ddAddBig_form {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (hl : Leads x.hi y.hi)
    (hc : |x.hi| + |y.hi| ≤ 1000 * |x.hi + y.hi| + slack) :
    ∃ X Y, IsDouble X ∧ IsDouble Y ∧ Leads X Y ∧ b.ddAddBig x y = b.fastTwoSum X Y
      ∧ |X + Y - (x.val + y.val)| ≤ 3.01 * (U * U) * (|x.hi| + |y.hi|) := by
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hx.hi hy.hi hl
  obtain ⟨h₁, h₂⟩ := b.addHigh_form hx hy s₁ s₂ s₃ hc
  exact ⟨_, _, s₁.hi, b.rnd_double _, h₁, rfl, h₂⟩

/-- `add_positive`, whichever operand is the larger. -/
theorem ddAddPos_err {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (x₀ : 0 ≤ x.hi) (y₀ : 0 ≤ y.hi) :
    (b.ddAddPos x y).Ok ∧ |(b.ddAddPos x y).val - (x.val + y.val)| ≤ 3.01 * (U * U) * (x.hi + y.hi) := by
  obtain ⟨s₁, s₂, s₃⟩ := b.twoSum_spec hx.hi hy.hi
  obtain ⟨h₁, h₂⟩ := b.addHigh_form hx hy s₁ s₂ s₃ (by
    rw [abs_of_nonneg x₀, abs_of_nonneg y₀, abs_of_nonneg (by linarith)]; linarith [slack_pos])
  obtain ⟨r₁, r₂, -⟩ := b.fastTwoSum_spec s₁.hi (b.rnd_double _) h₁
  rw [abs_of_nonneg x₀, abs_of_nonneg y₀] at h₂
  unfold Machine.ddAddPos
  dsimp only
  rw [r₂]; exact ⟨r₁, h₂⟩

theorem ddAddBig_err {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (hl : Leads x.hi y.hi)
    (hc : |x.hi| + |y.hi| ≤ 1000 * |x.hi + y.hi| + slack) :
    (b.ddAddBig x y).Ok ∧ |(b.ddAddBig x y).val - (x.val + y.val)| ≤ 3.01 * (U * U) * (|x.hi| + |y.hi|) := by
  obtain ⟨X, Y, h₁, h₂, h₃, h₄, h₅⟩ := b.ddAddBig_form hx hy hl hc
  obtain ⟨s₁, s₂, -⟩ := b.fastTwoSum_spec h₁ h₂ h₃
  rw [h₄, s₂]; exact ⟨s₁, h₅⟩

/-- Where the first operand leads, `add_dominant(dd, double)` is `add(dd, double)`. -/
theorem ddAddBigOne_eq {x : DD ℝ} {y : ℝ} (hx : x.Ok) (hy : IsDouble y) (hl : Leads x.hi y) : b.ddAddBigOne x y = b.ddAddOne x y := by
  obtain ⟨-, s₂, s₃⟩ := b.fastTwoSum_spec hx.hi hy hl
  obtain ⟨-, t₂, t₃⟩ := b.twoSum_spec hx.hi hy
  have e : b.fastTwoSum x.hi y = b.twoSum x.hi y := by
    have h : (b.fastTwoSum x.hi y).hi = (b.twoSum x.hi y).hi := by rw [s₃, t₃]
    have l : (b.fastTwoSum x.hi y).lo = (b.twoSum x.hi y).lo := by unfold DD.val at s₂ t₂; linarith
    cases hs : b.fastTwoSum x.hi y; cases ht : b.twoSum x.hi y
    rw [hs, ht] at h l; simp_all
  unfold Machine.ddAddBigOne Machine.ddAddOne
  rw [e]

/-- `add_dominant(dd, double)`. -/
theorem ddAddBigOne_err {x : DD ℝ} {y : ℝ} (hx : x.Ok) (hy : IsDouble y) (hl : Leads x.hi y)
    (hc : |x.hi| + |y| ≤ 1000 * |x.hi + y| + slack) :
    (b.ddAddBigOne x y).Ok ∧ |(b.ddAddBigOne x y).val - (x.val + y)| ≤ 2.01 * (U * U) * (|x.hi| + |y|) := by
  have small := slack_pos
  have hU := U_val
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hx.hi hy hl
  have x₁ := hx.small
  have e₁ := (b.sum_err hx.hi hy).1
  rw [← s₃] at e₁
  unfold Machine.ddAddBigOne
  dsimp only
  set s := b.fastTwoSum x.hi y
  have a₀ := abs_add_le x.hi y
  have s₄ := abs_sub_abs_le_abs_sub (x.hi + y) s.hi
  have s₅ := abs_sub_abs_le_abs_sub s.hi (x.hi + y)
  rw [abs_sub_comm] at s₄
  have s₆ := s₁.small
  have c₁ := (b.sum_err s₁.lo hx.lo).1
  have c₂ := abs_add_le s.lo x.lo
  have c₃ := abs_sub_abs_le_abs_sub (b.rnd (s.lo + x.lo)) (s.lo + x.lo)
  have p₁ := abs_nonneg x.hi
  have p₂ := abs_nonneg y
  obtain ⟨r₁, r₂⟩ := b.fastTwoSum_rnd s₁.hi (leads_of (by rw [hU] at *; linarith) : Leads s.hi (b.rnd (s.lo + x.lo)))
  refine ⟨r₁, ?_⟩
  rw [r₂]
  have split : s.hi + b.rnd (s.lo + x.lo) - (x.val + y) = b.rnd (s.lo + x.lo) - (s.lo + x.lo) := by
    unfold DD.val at *; linarith
  rw [split]
  rw [hU] at *; linarith

/-- The shared end of the products: the high product's error, the cross products and the sum of the low parts. -/
theorem prod_end {x y c : ℝ} (d : ℝ) (hx : IsDouble x) (hy : IsDouble y) (hc : |c| ≤ 2.01 * U * |x * y| + 4 * η) :
    let r := b.fastTwoSum (b.twoProd x y).hi (b.rnd ((b.twoProd x y).lo + c))
    r.Ok ∧ |r.val - (x * y + d)| ≤ |c - d| + (U * |(b.twoProd x y).lo + c| + 2 * η) := by
  have hη := η_le_slack
  have hη₀ := η_pos
  have hU := U_val
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hx hy
  intro r
  set p := b.twoProd x y
  have p₆ := abs_sub_abs_le_abs_sub (x * y) p.hi
  rw [abs_sub_comm] at p₆
  have c₁ := b.rnd_err (p.lo + c)
  have c₂ := abs_add_le p.lo c
  have c₃ := abs_sub_abs_le_abs_sub (b.rnd (p.lo + c)) (p.lo + c)
  have A₀ := abs_nonneg (x * y)
  have l : Leads p.hi (b.rnd (p.lo + c)) := leads_of (by
    rw [hU] at hc p₄ p₅ c₁; linarith)
  obtain ⟨r₁, r₂⟩ := b.fastTwoSum_rnd p₁ l
  refine ⟨r₁, ?_⟩
  rw [r₂]
  have split : p.hi + b.rnd (p.lo + c) - (x * y + d)
      = (b.rnd (p.lo + c) - (p.lo + c)) + (c - d) + (p.val - x * y) := by unfold DD.val; ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le (b.rnd (p.lo + c) - (p.lo + c)) (c - d)
  linarith

theorem ddMul_err {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) :
    (b.ddMul x y).Ok ∧ |(b.ddMul x y).val - x.val * y.val| ≤ 8.02 * (U * U) * (|x.hi| * |y.hi|) + 8 * η := by
  have hη₀ := η_pos
  have hU := U_val
  have x₁ : |x.hi * y.lo| ≤ U * (|x.hi| * |y.hi|) := by
    rw [abs_mul]; calc _ ≤ |x.hi| * (U * |y.hi|) := by gcongr; exact hy.small
      _ = _ := by ring
  have x₂ : |x.lo * y.hi| ≤ U * (|x.hi| * |y.hi|) := by
    rw [abs_mul]; calc _ ≤ (U * |x.hi|) * |y.hi| := by gcongr; exact hx.small
      _ = _ := by ring
  have x₃ : |x.lo * y.lo| ≤ U * U * (|x.hi| * |y.hi|) := by
    rw [abs_mul]; calc _ ≤ (U * |x.hi|) * (U * |y.hi|) := by gcongr; exacts [hx.small, hy.small]
      _ = _ := by ring
  have q₁ := b.prod_err 20 x.hi y.lo
  have q₂ := b.prod_err 21 x.lo y.hi
  have A : |x.hi * y.hi| = |x.hi| * |y.hi| := abs_mul _ _
  have A₀ : 0 ≤ |x.hi| * |y.hi| := by positivity
  set c := b.rnd (b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi) with hc
  have r := b.rnd_err (b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi)
  rw [← hc] at r
  have s₁ : |b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi - (x.hi * y.lo + x.lo * y.hi)|
      ≤ 2 * (U * U) * (|x.hi| * |y.hi|) + 2 * η := by
    calc _ = |(b.prod 20 x.hi y.lo - x.hi * y.lo) + (b.prod 21 x.lo y.hi - x.lo * y.hi)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  have s₂ := abs_add_le (x.hi * y.lo) (x.lo * y.hi)
  have s₃ := abs_sub_abs_le_abs_sub (b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi) (x.hi * y.lo + x.lo * y.hi)
  have c₁ := abs_sub_abs_le_abs_sub c (b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi)
  have d₁ : |c - (x.hi * y.lo + x.lo * y.hi)| ≤ 4.01 * (U * U) * (|x.hi| * |y.hi|) + 4 * η := by
    calc _ = |(c - (b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi))
          + (b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi - (x.hi * y.lo + x.lo * y.hi))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  have c₂ : |c| ≤ 2.01 * U * (|x.hi| * |y.hi|) + 4 * η := by rw [hU] at *; linarith
  obtain ⟨k₁, k₂⟩ := b.prod_end (c := c) (x.hi * y.lo + x.lo * y.hi) hx.hi hy.hi (by rw [A]; exact c₂)
  refine ⟨k₁, ?_⟩
  have p₅ := (b.twoProd_spec hx.hi hy.hi).2.2.2.2
  have p₆ := abs_add_le (b.twoProd x.hi y.hi).lo c
  rw [A] at p₅
  change |(b.fastTwoSum (b.twoProd x.hi y.hi).hi (b.rnd ((b.twoProd x.hi y.hi).lo + c))).val - _| ≤ _
  set r' := b.fastTwoSum (b.twoProd x.hi y.hi).hi (b.rnd ((b.twoProd x.hi y.hi).lo + c))
  calc |r'.val - x.val * y.val| = |(r'.val - (x.hi * y.hi + (x.hi * y.lo + x.lo * y.hi))) - x.lo * y.lo| := by
        unfold DD.val; congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by rw [hU] at *; linarith

/-- `mul(dd, double)`. -/
theorem ddMulOne_err {x : DD ℝ} {y : ℝ} (hx : x.Ok) (hy : IsDouble y) :
    (b.ddMulOne x y).Ok ∧ |(b.ddMulOne x y).val - x.val * y| ≤ 3.01 * (U * U) * (|x.hi| * |y|) + 4 * η := by
  have hη₀ := η_pos
  have hU := U_val
  have x₂ : |x.lo * y| ≤ U * (|x.hi| * |y|) := by
    rw [abs_mul]; calc _ ≤ (U * |x.hi|) * |y| := by gcongr; exact hx.small
      _ = _ := by ring
  have A : |x.hi * y| = |x.hi| * |y| := abs_mul _ _
  have A₀ : 0 ≤ |x.hi| * |y| := by positivity
  have q₂ := b.prod_err 22 x.lo y
  set c := b.prod 22 x.lo y with hc
  have c₁ := abs_sub_abs_le_abs_sub c (x.lo * y)
  obtain ⟨k₁, k₂⟩ := b.prod_end (c := c) (x.lo * y) hx.hi hy (by rw [A]; rw [hU] at *; linarith)
  refine ⟨k₁, ?_⟩
  have p₅ := (b.twoProd_spec hx.hi hy).2.2.2.2
  have p₆ := abs_add_le (b.twoProd x.hi y).lo c
  rw [A] at p₅
  change |(b.fastTwoSum (b.twoProd x.hi y).hi (b.rnd ((b.twoProd x.hi y).lo + c))).val - _| ≤ _
  set r' := b.fastTwoSum (b.twoProd x.hi y).hi (b.rnd ((b.twoProd x.hi y).lo + c))
  calc |r'.val - x.val * y| = |r'.val - (x.hi * y + x.lo * y)| := by
        unfold DD.val; congr 1; ring
    _ ≤ _ := k₂
    _ ≤ _ := by rw [hU] at *; linarith

theorem ddSqr_err {x : DD ℝ} (hx : x.Ok) :
    (b.ddSqr x).Ok ∧ |(b.ddSqr x).val - x.val * x.val| ≤ 6.02 * (U * U) * (|x.hi| * |x.hi|) + 4 * η := by
  have hη₀ := η_pos
  have hU := U_val
  have two : b.rnd (2 * x.hi) = 2 * x.hi := by
    have := hx.hi.mul_zpow (k := 1) (by norm_num)
    rw [zpow_one, mul_comm] at this
    exact b.rnd_eq this
  have x₂ : |2 * x.hi * x.lo| ≤ 2 * U * (|x.hi| * |x.hi|) := by
    rw [abs_mul, abs_mul, abs_two]; calc _ ≤ 2 * |x.hi| * (U * |x.hi|) := by gcongr; exact hx.small
      _ = _ := by ring
  have x₃ : |x.lo * x.lo| ≤ U * U * (|x.hi| * |x.hi|) := by
    rw [abs_mul]; calc _ ≤ (U * |x.hi|) * (U * |x.hi|) := by gcongr <;> exact hx.small
      _ = _ := by ring
  have A : |x.hi * x.hi| = |x.hi| * |x.hi| := abs_mul _ _
  have A₀ : 0 ≤ |x.hi| * |x.hi| := by positivity
  have q₂ := b.prod_err 23 (2 * x.hi) x.lo
  set c := b.prod 23 (2 * x.hi) x.lo with hc
  have c₁ := abs_sub_abs_le_abs_sub c (2 * x.hi * x.lo)
  obtain ⟨k₁, k₂⟩ := b.prod_end (c := c) (2 * x.hi * x.lo) hx.hi hx.hi (by rw [A]; rw [hU] at *; linarith)
  have p₅ := (b.twoProd_spec hx.hi hx.hi).2.2.2.2
  have p₆ := abs_add_le (b.twoProd x.hi x.hi).lo c
  rw [A] at p₅
  have e : b.ddSqr x = b.fastTwoSum (b.twoProd x.hi x.hi).hi (b.rnd ((b.twoProd x.hi x.hi).lo + c)) := by
    unfold Machine.ddSqr; rw [two]
  rw [e]
  refine ⟨k₁, ?_⟩
  set r' := b.fastTwoSum (b.twoProd x.hi x.hi).hi (b.rnd ((b.twoProd x.hi x.hi).lo + c))
  calc |r'.val - x.val * x.val| = |(r'.val - (x.hi * x.hi + 2 * x.hi * x.lo)) - x.lo * x.lo| := by
        unfold DD.val; congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by rw [hU] at *; linarith

/-- `div`, where the quotient stays in the double range: within `21.3·U²` of it, and half the least double. -/
theorem ddDiv_wide' {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (x₀ : 2 ^ (-800 : ℤ) ≤ |x.hi|)
    (y₀ : y.hi ≠ 0) (y₁ : 2 ^ (-1020 : ℤ) * |y.hi| ≤ |x.hi|) (y₂ : |y.hi| ≤ 2 ^ (1020 : ℤ)) :
    (b.ddDiv x y).Ok ∧ (b.ddDiv x y).Nearest
      ∧ |(b.ddDiv x y).val * y.val - x.val| ≤ 21.3 * (U * U) * |x.hi| + 1.001 * (η * |y.hi|) := by
  have hU := U_val
  have hη₀ := η_pos
  have Y₀ : 0 < |y.hi| := abs_pos.2 y₀
  have yh₀ := y₀
  unfold Machine.ddDiv
  dsimp only
  -- how little the subnormal range matters
  have tiny₁ : η ≤ U * U * U * |x.hi| := by
    have e₂ : U * U * U * 2 ^ (-800 : ℤ) = 2 ^ (-959 : ℤ) := by
      unfold U; rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_left x₀ (by have := U_pos; positivity))
    rw [e₂]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have X₀ : 0 < |x.hi| := lt_of_lt_of_le (by positivity) x₀
  -- the reciprocal
  have i₁ : |b.rnd (1 / y.hi) - 1 / y.hi| ≤ U * |1 / y.hi| := by
    refine b.rnd_err_normal ?_
    rw [abs_div, abs_one, le_div_iff₀ Y₀]
    calc _ ≤ (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ (1020 : ℤ) := by gcongr
      _ ≤ 1 := by rw [← zpow_add₀ (by norm_num)]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  set I := b.rnd (1 / y.hi)
  have i₂ : |I * y.hi - 1| ≤ U := by
    have : I * y.hi - 1 = (I - 1 / y.hi) * y.hi := by field_simp
    rw [this, abs_mul]
    calc _ ≤ U * |1 / y.hi| * |y.hi| := by gcongr
      _ = U := by rw [mul_assoc, ← abs_mul, one_div_mul_cancel yh₀, abs_one, mul_one]
  have iY : |I| * |y.hi| ≤ 1 + U ∧ 1 - U ≤ |I| * |y.hi| := by
    rw [← abs_mul]
    have h := abs_le.1 i₂
    rw [abs_of_nonneg (by rw [hU] at h; linarith)]
    constructor <;> linarith
  -- the first digit
  have q₁ : |b.rnd (x.hi * I) - x.hi * I| ≤ U * |x.hi * I| := by
    refine b.rnd_err_normal ?_
    rw [abs_mul]
    refine le_of_mul_le_mul_right ?_ Y₀
    have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 4 * 2 ^ (-1020 : ℤ) := by
      rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    calc (2 : ℝ) ^ (-1022 : ℤ) * |y.hi| = 1 / 4 * (2 ^ (-1020 : ℤ) * |y.hi|) := by rw [e]; ring
      _ ≤ 1 / 4 * |x.hi| := by gcongr
      _ ≤ |x.hi| * (|I| * |y.hi|) := by
        have := iY.2
        rw [hU] at this
        have : 1 / 4 ≤ |I| * |y.hi| := by linarith
        calc _ = |x.hi| * (1 / 4) := by ring
          _ ≤ _ := by gcongr
      _ = _ := by ring
  clear x₀ y₁ y₂ i₁ -- linarith stumbles over their powers
  set q := b.rnd (x.hi * I)
  have dq : IsDouble q := b.rnd_double _
  have q₂ : |q * y.hi - x.hi| ≤ 2.01 * U * |x.hi| := by
    calc |q * y.hi - x.hi| = |(q - x.hi * I) * y.hi + x.hi * (I * y.hi - 1)| := by congr 1; ring
      _ ≤ |(q - x.hi * I) * y.hi| + |x.hi * (I * y.hi - 1)| := abs_add_le _ _
      _ ≤ U * |x.hi * I| * |y.hi| + |x.hi| * U := by rw [abs_mul, abs_mul]; gcongr
      _ = U * |x.hi| * (|I| * |y.hi|) + |x.hi| * U := by rw [abs_mul]; ring
      _ ≤ U * |x.hi| * (1 + U) + |x.hi| * U := by have := U_pos; gcongr; exact iY.1
      _ ≤ _ := by rw [hU] at *; linarith
  have q₃ : |q * y.hi| ≤ (1 + 2.01 * U) * |x.hi| := by
    have := abs_sub_abs_le_abs_sub (q * y.hi) x.hi
    linarith
  have q₄ : |q * y.lo| ≤ U * ((1 + 2.01 * U) * |x.hi|) := by
    rw [abs_mul]
    calc _ ≤ |q| * (U * |y.hi|) := by gcongr; exact hy.small
      _ = U * |q * y.hi| := by rw [abs_mul]; ring
      _ ≤ _ := by have := U_pos; gcongr
  -- the remainder
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec dq hy.hi
  set p := b.twoProd q y.hi
  have a₁ : |x.hi - p.hi| ≤ 3.02 * U * |x.hi| := by
    calc |x.hi - p.hi| = |-(q * y.hi - x.hi) - (p.hi - q * y.hi)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by rw [abs_neg, hU] at *; linarith
  have a₂ : |x.hi| ≤ |p.hi| + |x.hi - p.hi| := by
    calc |x.hi| = |p.hi + (x.hi - p.hi)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have d₁ : IsDouble (x.hi - p.hi) := hx.hi.sub_of_le p₁ (by rw [hU] at *; linarith) (by rw [hU] at *; linarith)
  rw [b.rnd_eq d₁]
  have a₃ := (b.sum_err d₁ p₂.neg).1
  rw [← sub_eq_add_neg] at a₃
  have a₄ : |x.hi - p.hi - p.lo - (x.hi - q * y.hi)| ≤ η := by
    calc _ = |-(p.val - q * y.hi)| := by unfold DD.val; congr 1; ring
      _ ≤ _ := by rw [abs_neg]; exact p₃
  have a₅ : |x.hi - p.hi - p.lo| ≤ |x.hi - p.hi - p.lo - (x.hi - q * y.hi)| + |q * y.hi - x.hi| := by
    calc _ = |(x.hi - p.hi - p.lo - (x.hi - q * y.hi)) - (q * y.hi - x.hi)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have c₁ := b.prod_err 24 q y.lo
  have c₂ := b.rnd_err (x.lo - b.prod 24 q y.lo)
  have c₃ : |x.lo - b.prod 24 q y.lo| ≤ |x.lo| + |q * y.lo| + |b.prod 24 q y.lo - q * y.lo| := by
    calc _ = |x.lo - q * y.lo - (b.prod 24 q y.lo - q * y.lo)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
  have x₂ := hx.small
  set A := b.rnd (x.hi - p.hi - p.lo)
  set C := b.rnd (x.lo - b.prod 24 q y.lo)
  have r₁ := (b.sum_err (b.rnd_double (x.hi - p.hi - p.lo)) (b.rnd_double (x.lo - b.prod 24 q y.lo))).1
  have r₂ : |A + C - (x.val - q * y.val)| ≤ 5.06 * (U * U) * |x.hi| := by
    calc _ = |(A - (x.hi - p.hi - p.lo)) + (x.hi - p.hi - p.lo - (x.hi - q * y.hi)) + (C - (x.lo - b.prod 24 q y.lo))
          - (b.prod 24 q y.lo - q * y.lo)| := by unfold DD.val; congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by rw [hU] at *; linarith
  have r₃ : |x.val - q * y.val| ≤ 4.02 * U * |x.hi| := by
    calc _ = |-(q * y.hi - x.hi) + x.lo - q * y.lo| := by unfold DD.val; congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by rw [abs_neg, hU] at *; linarith
  have r₄ := abs_sub_abs_le_abs_sub (A + C) (x.val - q * y.val)
  set r := b.rnd (A + C)
  have r₅ : |r - (x.val - q * y.val)| ≤ 9.1 * (U * U) * |x.hi| := by
    calc _ = |(r - (A + C)) + (A + C - (x.val - q * y.val))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  have r₆ : |r| ≤ 4.03 * U * |x.hi| := by
    have := abs_sub_abs_le_abs_sub r (x.val - q * y.val)
    rw [hU] at *; linarith
  -- the second digit
  have s₁ := b.rnd_err (r * I)
  have s₂ : |r * I| ≤ 4.03 * U * |x.hi * I| := by
    rw [abs_mul, abs_mul]
    calc _ ≤ 4.03 * U * |x.hi| * |I| := by gcongr
      _ = _ := by ring
  have s₃ := abs_sub_abs_le_abs_sub (b.rnd (r * I)) (r * I)
  have s₄ := abs_sub_abs_le_abs_sub (x.hi * I) q
  rw [abs_sub_comm] at s₄
  have l : Leads q (b.rnd (r * I)) := leads_of (by
    have := η_le_slack
    have := abs_nonneg (x.hi * I)
    rw [hU] at s₁ s₂ q₁; linarith)
  obtain ⟨f₁, f₂⟩ := b.fastTwoSum_rnd dq l
  refine ⟨f₁, b.fastTwoSum_nearest dq (b.rnd_double _) l, ?_⟩
  rw [f₂]
  have yv := hy.val_le
  have g₁ : |I * y.val - 1| ≤ 2.01 * U := by
    calc _ = |(I * y.hi - 1) + I * y.lo| := by unfold DD.val; congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ U + |I| * (U * |y.hi|) := by rw [abs_mul]; gcongr; exact hy.small
      _ = U + U * (|I| * |y.hi|) := by ring
      _ ≤ U + U * (1 + U) := by have := U_pos; gcongr; exact iY.1
      _ ≤ _ := by rw [hU]; norm_num
  have g₂ : |r * (I * y.val - 1)| ≤ 4.03 * U * |x.hi| * (2.01 * U) := by rw [abs_mul]; gcongr
  have g₃ : |(b.rnd (r * I) - r * I) * y.val| ≤ 4.04 * (U * U) * |x.hi| + 1.001 * (η * |y.hi|) := by
    rw [abs_mul]
    calc _ ≤ (U * |r * I| + η) * ((1 + U) * |y.hi|) := by gcongr
      _ = (1 + U) * (U * |r| * (|I| * |y.hi|) + η * |y.hi|) := by rw [abs_mul]; ring
      _ ≤ (1 + U) * (U * (4.03 * U * |x.hi|) * (1 + U) + η * |y.hi|) := by
        have := U_pos; gcongr; exact iY.1
      _ ≤ _ := by have : 0 ≤ η * |y.hi| := by positivity
                  rw [hU] at *; linarith
  calc _ = |(r - (x.val - q * y.val)) + r * (I * y.val - 1) + (b.rnd (r * I) - r * I) * y.val| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [hU] at *; linarith

theorem ddDiv_wide {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (x₀ : 2 ^ (-800 : ℤ) ≤ |x.hi|)
    (y₀ : y.hi ≠ 0) (y₁ : 2 ^ (-1020 : ℤ) * |y.hi| ≤ |x.hi|) (y₂ : |y.hi| ≤ 2 ^ (1020 : ℤ)) :
    (b.ddDiv x y).Ok ∧ |(b.ddDiv x y).val * y.val - x.val| ≤ 21.3 * (U * U) * |x.hi| + 1.001 * (η * |y.hi|) :=
  have h := b.ddDiv_wide' hx hy x₀ y₀ y₁ y₂
  ⟨h.1, h.2.2⟩

/-- `div`, far from the ends of the double range: within `21.5·U²` of the quotient. -/
theorem ddDiv_err' {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (x₀ : x.hi = 0 ∨ 2 ^ (-400 : ℤ) ≤ |x.hi|)
    (y₀ : 2 ^ (-400 : ℤ) ≤ |y.hi|) (y₁ : |y.hi| ≤ 2 ^ (400 : ℤ)) :
    (b.ddDiv x y).Ok ∧ (b.ddDiv x y).Nearest ∧ |(b.ddDiv x y).val * y.val - x.val| ≤ 21.5 * (U * U) * |x.hi| := by
  have Y₀ : 0 < |y.hi| := lt_of_lt_of_le (by positivity) y₀
  rcases x₀ with x₀ | x₀
  · -- 0 / y
    have l₀ : x.lo = 0 := by have := hx.small; rw [x₀, abs_zero, mul_zero] at this; exact abs_nonpos_iff.1 this
    have z := b.rnd_zero
    have p₀ : ∀ t : ℝ, b.prod 24 0 t = 0 := fun t => by unfold Machine.prod; simp [z]
    have e : b.twoProd 0 y.hi = ⟨0, 0⟩ := by simp [Machine.twoProd, z]
    unfold Machine.ddDiv
    dsimp only
    rw [x₀, l₀, zero_mul, z, e, p₀]
    simp only [sub_self, z, zero_mul, add_zero]
    obtain ⟨h₁, h₂, -⟩ := b.fastTwoSum_spec isDouble_zero isDouble_zero (.inr (.inl rfl))
    refine ⟨h₁, b.fastTwoSum_nearest isDouble_zero isDouble_zero (.inr (.inl rfl)), ?_⟩
    rw [h₂]; simp [DD.val, x₀, l₀]
  · have up : ∀ {m n : ℤ}, m ≤ n → (2 : ℝ) ^ m ≤ 2 ^ n := fun h => zpow_le_zpow_right₀ (by norm_num) h
    obtain ⟨h₁, hn, h₂⟩ := b.ddDiv_wide' hx hy ((up (by norm_num)).trans x₀) (abs_pos.1 Y₀) (by
      calc _ ≤ (2 : ℝ) ^ (-1020 : ℤ) * 2 ^ (400 : ℤ) := by gcongr
        _ ≤ 2 ^ (-400 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; exact up (by norm_num)
        _ ≤ _ := x₀) (y₁.trans (up (by norm_num)))
    refine ⟨h₁, hn, h₂.trans ?_⟩
    -- how little the subnormal range matters
    have e₁ : η * 2 ^ (400 : ℤ) = 2 ^ (-675 : ℤ) := by unfold η; rw [← zpow_add₀ (by norm_num)]; norm_num
    have e₂ : U * U * U * 2 ^ (-400 : ℤ) = 2 ^ (-559 : ℤ) := by
      unfold U; rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
    have tiny : η * |y.hi| ≤ U * U * U * |x.hi| := by
      have := U_pos; have := η_pos
      calc _ ≤ η * 2 ^ (400 : ℤ) := by gcongr
        _ ≤ U * U * U * 2 ^ (-400 : ℤ) := by rw [e₁, e₂]; exact up (by norm_num)
        _ ≤ _ := by gcongr
    have := abs_nonneg x.hi
    rw [U_val] at *; linarith

theorem ddDiv_err {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (x₀ : x.hi = 0 ∨ 2 ^ (-400 : ℤ) ≤ |x.hi|)
    (y₀ : 2 ^ (-400 : ℤ) ≤ |y.hi|) (y₁ : |y.hi| ≤ 2 ^ (400 : ℤ)) :
    (b.ddDiv x y).Ok ∧ |(b.ddDiv x y).val * y.val - x.val| ≤ 21.5 * (U * U) * |x.hi| :=
  have h := b.ddDiv_err' hx hy x₀ y₀ y₁
  ⟨h.1, h.2.2⟩

/-- `div` of a numerator near the bottom of the double range by a divisor near 1: as small, and still a double-double. -/
theorem ddDiv_small {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (x₀ : |x.hi| ≤ 1 / 2 ^ 200) (y₀ : 1 / 2 ≤ |y.hi|) (y₁ : |y.hi| ≤ 5) :
    (b.ddDiv x y).Ok ∧ |(b.ddDiv x y).val| ≤ 1 / 2 ^ 190 := by
  have hU := U_val
  have hη := η_pos
  have hs := η_le_slack
  have hη' : 1000000 * η ≤ 1 / 2 ^ 200 := by
    have : slack ≤ 1 / 2 ^ 200 := by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have yh₀ : y.hi ≠ 0 := by intro h; rw [h, abs_zero] at y₀; norm_num at y₀
  have X := abs_nonneg x.hi
  unfold Machine.ddDiv
  dsimp only
  have i₁ := b.rnd_err (1 / y.hi)
  have i₀ : |1 / y.hi| ≤ 2 := by rw [abs_div, abs_one, div_le_iff₀ (by linarith)]; linarith
  set I := b.rnd (1 / y.hi)
  have i₂ : |I| ≤ 2.0001 := by
    have := abs_sub_abs_le_abs_sub I (1 / y.hi); rw [hU] at i₁; norm_num at hη' ⊢; linarith
  have i₃ : |I * y.hi - 1| ≤ 1.001 * U := by
    have e : I * y.hi - 1 = (I - 1 / y.hi) * y.hi := by field_simp
    have h₁ : |1 / y.hi| * |y.hi| = 1 := by rw [← abs_mul, one_div_mul_cancel yh₀, abs_one]
    rw [e, abs_mul]
    calc _ ≤ (U * |1 / y.hi| + η) * |y.hi| := by gcongr
      _ = U * (|1 / y.hi| * |y.hi|) + η * |y.hi| := by ring
      _ ≤ U * 1 + η * 5 := by rw [h₁]; gcongr
      _ ≤ _ := by rw [hU]; norm_num at hη' ⊢; linarith
  have q₀ := b.rnd_err (x.hi * I)
  have xI : |x.hi * I| ≤ 2.0001 * |x.hi| := by rw [abs_mul, mul_comm]; gcongr
  set q := b.rnd (x.hi * I)
  have q₁ := abs_sub_abs_le_abs_sub q (x.hi * I)
  have q₂ : |q * y.hi - x.hi| ≤ 2.01 * U * |x.hi| + 5 * η := by
    have e : q * y.hi - x.hi = (q - x.hi * I) * y.hi + x.hi * (I * y.hi - 1) := by ring
    have h₁ : |x.hi * (I * y.hi - 1)| ≤ |x.hi| * (1.001 * U) := by rw [abs_mul]; gcongr
    have h₂ : |I| * |y.hi| ≤ 1 + 1.001 * U := by
      rw [← abs_mul]
      have := abs_sub_abs_le_abs_sub (I * y.hi) 1
      rw [abs_one] at this; linarith
    have h₃ : |(q - x.hi * I) * y.hi| ≤ U * (|x.hi| * (1 + 1.001 * U)) + η * 5 := by
      rw [abs_mul]
      calc _ ≤ (U * |x.hi * I| + η) * |y.hi| := by gcongr
        _ = U * (|x.hi| * (|I| * |y.hi|)) + η * |y.hi| := by rw [abs_mul]; ring
        _ ≤ _ := by have := U_pos; gcongr
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith
  have q₃ := abs_sub_abs_le_abs_sub (q * y.hi) x.hi
  have qy : |q * y.lo| ≤ U * |q * y.hi| := by
    rw [abs_mul, abs_mul]
    calc _ ≤ |q| * (U * |y.hi|) := by gcongr; exact hy.small
      _ = _ := by ring
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec (b.rnd_double (x.hi * I)) hy.hi
  change IsDouble (b.twoProd q y.hi).hi at p₁
  change IsDouble (b.twoProd q y.hi).lo at p₂
  change |(b.twoProd q y.hi).hi - q * y.hi| ≤ _ at p₄
  change |(b.twoProd q y.hi).lo| ≤ _ at p₅
  set p := b.twoProd q y.hi
  have a₁ := (b.sum_err hx.hi p₁.neg).1
  rw [← sub_eq_add_neg] at a₁
  have a₂ : |x.hi - p.hi| ≤ |q * y.hi - x.hi| + |p.hi - q * y.hi| := by
    calc _ = |-(q * y.hi - x.hi) - (p.hi - q * y.hi)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by rw [abs_neg])
  have a₃ := abs_sub_abs_le_abs_sub (b.rnd (x.hi - p.hi)) (x.hi - p.hi)
  set A := b.rnd (x.hi - p.hi)
  have c₁ := b.rnd_err (A - p.lo)
  have c₂ := abs_sub A p.lo
  have c₃ := abs_sub_abs_le_abs_sub (b.rnd (A - p.lo)) (A - p.lo)
  set C := b.rnd (A - p.lo)
  have d₁ := b.prod_err 24 q y.lo
  have d₂ := abs_sub_abs_le_abs_sub (b.prod 24 q y.lo) (q * y.lo)
  have d₃ := b.rnd_err (x.lo - b.prod 24 q y.lo)
  have d₄ := abs_sub x.lo (b.prod 24 q y.lo)
  have d₅ := abs_sub_abs_le_abs_sub (b.rnd (x.lo - b.prod 24 q y.lo)) (x.lo - b.prod 24 q y.lo)
  set D := b.rnd (x.lo - b.prod 24 q y.lo)
  have e₁ := b.rnd_err (C + D)
  have e₂ := abs_add_le C D
  have e₃ := abs_sub_abs_le_abs_sub (b.rnd (C + D)) (C + D)
  have xl := hx.small
  have r₁ : |b.rnd (C + D)| ≤ 10 * U * |x.hi| + 40 * η := by rw [hU] at *; linarith
  set r := b.rnd (C + D)
  have s₁ := b.rnd_err (r * I)
  have s₂ : |r * I| ≤ 2.0001 * |r| := by rw [abs_mul, mul_comm]; gcongr
  have s₃ := abs_sub_abs_le_abs_sub (b.rnd (r * I)) (r * I)
  have q₄ : 0.1999 * |x.hi| ≤ |x.hi * I| := by
    have h₁ : 1 - 1.001 * U ≤ |I| * |y.hi| := by
      rw [← abs_mul]
      have := abs_sub_abs_le_abs_sub 1 (I * y.hi)
      rw [abs_one, abs_sub_comm] at this; linarith
    have h₂ : |I| * |y.hi| ≤ |I| * 5 := by gcongr
    have h₃ : 0.1999 ≤ |I| := by rw [hU] at h₁; linarith
    rw [abs_mul, mul_comm]; gcongr
  have q₅ := abs_sub_abs_le_abs_sub (x.hi * I) q
  rw [abs_sub_comm] at q₅
  have l : Leads q (b.rnd (r * I)) := leads_of (by rw [hU] at *; linarith)
  obtain ⟨f₁, f₂⟩ := b.fastTwoSum_rnd (b.rnd_double (x.hi * I)) l
  refine ⟨f₁, ?_⟩
  rw [f₂]
  refine (abs_add_le _ _).trans ?_
  change |q| + _ ≤ _
  have e : (1 : ℝ) / 2 ^ 190 = 1024 * (1 / 2 ^ 200) := by norm_num
  rw [e]
  generalize (1 : ℝ) / 2 ^ 200 = σ at *
  rw [hU] at *; linarith

/-! ## Scaling by a power of two -/

/-- The low part is within half a last bit of the high one, which lies in `[2^(Q-1), 2^Q)`. -/
def _root_.Libq.DD.Tight (x : DD ℝ) : Prop := ∀ Q : ℤ, |x.hi| < 2 ^ Q → |x.lo| ≤ 2 ^ (Q - 54)

/-- A double times a power of two that keeps it normal. -/
theorem _root_.Libq.IsDouble.mul_zpow_big {x : ℝ} (h : IsDouble x) {P : ℤ} (hx : 2 ^ P ≤ |x|) {m : ℤ} (hm : -1022 ≤ P + m) :
    IsDouble (x * 2 ^ m) := by
  obtain ⟨n, e, hn, -, rfl⟩ := h
  have he : P - 52 ≤ e := by
    by_contra hc
    have h₁ : (2 : ℝ) ^ e ≤ 2 ^ (P - 53) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₂ : |(n : ℝ)| < 2 ^ 53 := by exact_mod_cast hn
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)] at hx
    have : |(n : ℝ)| * 2 ^ e < 2 ^ 53 * 2 ^ (P - 53) := by
      calc _ < (2 : ℝ) ^ 53 * 2 ^ e := by gcongr
        _ ≤ _ := by gcongr
    have e₁ : (2 : ℝ) ^ 53 * 2 ^ (P - 53) = 2 ^ P := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [e₁] at this; linarith
  exact ⟨n, e + m, hn, by omega, by rw [zpow_add₀ (by norm_num)]; ring⟩

/-- **`scale` of an exact sum** that stays normal is exact in the high part, and keeps the low one within half a last bit
of it. -/
theorem ddScale_normal {X Y : ℝ} (hX : IsDouble X) (hY : IsDouble Y) (hl : Leads X Y) {w : DD ℝ} (hw : w = b.fastTwoSum X Y)
    {P : ℤ} (big : 2 ^ P ≤ |w.hi|) (hP : -1020 ≤ P) {m : ℤ} (hm : -1020 ≤ P + m) :
    (b.ddScale w m).Ok ∧ (b.ddScale w m).hi = w.hi * 2 ^ m ∧ |(b.ddScale w m).val - w.val * 2 ^ m| ≤ η
      ∧ (b.ddScale w m).Tight := by
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hX hY hl
  rw [← hw] at s₁ s₂ s₃
  have M₀ : (0 : ℝ) < 2 ^ m := by positivity
  have P₀ : (0 : ℝ) < 2 ^ P := by positivity
  -- half a last bit of the sum
  have S₀ : X + Y ≠ 0 := fun h => by rw [s₃, h, b.rnd_zero, abs_zero] at big; linarith
  obtain ⟨k, k₁, k₂, k₃⟩ := spacing (X + Y) S₀
  obtain ⟨d, k₄⟩ := round_spacing k₁ k₂
  have near := (b.rnd_nearest (X + Y) _ d).trans k₄
  rw [← s₃] at near
  have big' : 2 ^ P / 2 ≤ |X + Y| := by
    have h₁ := (b.sum_err hX hY).2
    rw [← s₃] at h₁
    have h₂ : |w.hi| ≤ |X + Y| + |X + Y - w.hi| := by
      calc |w.hi| = |(X + Y) - (X + Y - w.hi)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [U_val] at h₁; linarith
  have k₅ : P - 53 ≤ k := by
    by_contra hc
    have h₁ : (2 : ℝ) ^ k ≤ 2 ^ (P - 54) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₂ : (2 : ℝ) ^ 53 * 2 ^ k ≤ 2 ^ 53 * 2 ^ (P - 54) := by gcongr
    have e₁ : (2 : ℝ) ^ 53 * 2 ^ (P - 54) = 2 ^ P / 2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num)]; congr 1; push_cast; ring
    rw [e₁] at h₂; linarith
  have low : (2 : ℝ) ^ (52 + k) ≤ |X + Y| := by
    rw [zpow_add₀ (by norm_num)]
    rcases k₃ with h | h
    · exact_mod_cast h
    · omega
  have low' : (2 : ℝ) ^ (52 + k) ≤ |w.hi| := by
    have dk : IsDouble (2 ^ (52 + k)) := isDouble_zpow (by omega)
    rw [s₃]
    rcases le_total 0 (X + Y) with h₀ | h₀
    · rw [abs_of_nonneg h₀] at low
      have := b.rnd_mono low
      rw [b.rnd_eq dk] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h₀] at low
      have := b.rnd_mono low
      rw [b.rnd_eq dk, b.rnd_neg] at this
      exact this.trans (neg_le_abs _)
  have lo₁ : |w.lo| ≤ 2 ^ (k - 1) := by
    have : w.lo = X + Y - w.hi := by unfold DD.val at s₂; linarith
    rw [this, abs_sub_comm, zpow_sub_one₀ (by norm_num)]
    linarith
  have half : (2 : ℝ) ^ (k - 1) ≤ U * |w.hi| := by
    have : (2 : ℝ) ^ (k - 1) = U * 2 ^ (52 + k) := by
      unfold U; rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [this]; have := U_pos; gcongr
  have hi : b.rnd (w.hi * 2 ^ m) = w.hi * 2 ^ m := b.rnd_eq (s₁.hi.mul_zpow_big big (by omega))
  have lo₂ : |b.rnd (w.lo * 2 ^ m)| ≤ 2 ^ (k - 1) * 2 ^ m := by
    have dk : IsDouble ((2 : ℝ) ^ (k - 1) * 2 ^ m) := by rw [← zpow_add₀ (by norm_num)]; exact isDouble_zpow (by omega)
    have h₁ : |w.lo * 2 ^ m| ≤ 2 ^ (k - 1) * 2 ^ m := by rw [abs_mul, abs_of_pos M₀]; gcongr
    obtain ⟨h₂, h₃⟩ := abs_le.1 h₁
    have h₄ := b.rnd_mono h₂
    have h₅ := b.rnd_mono h₃
    rw [b.rnd_neg, b.rnd_eq dk] at h₄
    rw [b.rnd_eq dk] at h₅
    exact abs_le.2 ⟨h₄, h₅⟩
  refine ⟨⟨b.rnd_double _, b.rnd_double _, ?_⟩, hi, ?_, fun Q hQ => ?_⟩
  · change |b.rnd (w.lo * 2 ^ m)| ≤ U * |b.rnd (w.hi * 2 ^ m)|
    rw [hi, abs_mul, abs_of_pos M₀, ← mul_assoc]
    exact lo₂.trans (by gcongr)
  · change |b.rnd (w.hi * 2 ^ m) + b.rnd (w.lo * 2 ^ m) - w.val * 2 ^ m| ≤ η
    rw [hi]
    have := b.rnd_mul_zpow s₁.lo m
    convert this using 2; unfold DD.val; ring
  · change |b.rnd (w.hi * 2 ^ m)| < _ at hQ
    rw [hi, abs_mul, abs_of_pos M₀] at hQ
    have h₁ : (2 : ℝ) ^ (52 + k + m) < 2 ^ Q := by
      rw [zpow_add₀ (by norm_num)]; exact lt_of_le_of_lt (by gcongr) hQ
    have h₂ := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h₁
    refine lo₂.trans ?_
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem ddScale_spec {X Y : ℝ} (hX : IsDouble X) (hY : IsDouble Y) (hl : Leads X Y) {w : DD ℝ} (hw : w = b.fastTwoSum X Y)
    (big : 3 / 4 ≤ |w.hi|) {m : ℤ} (hm : -1013 ≤ m) :
    (b.ddScale w m).Ok ∧ (b.ddScale w m).hi = w.hi * 2 ^ m ∧ |(b.ddScale w m).val - w.val * 2 ^ m| ≤ η := by
  obtain ⟨h₁, h₂, h₃, -⟩ := b.ddScale_normal hX hY hl hw (P := -1) (le_trans (by norm_num) big) (by norm_num) (m := m) (by omega)
  exact ⟨h₁, h₂, h₃⟩

end Build
end Libq
