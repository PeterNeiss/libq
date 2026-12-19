module

public import Libq.InvHypDouble

/-!
# asinh, acosh and atanh on the double-double tier

`kernels::asinh`, `acosh` and `atanh` (include/q/math/detail/dd.hpp): logarithms of x + √(x² ± 1), and of a quotient that
`log_reduce(n, d)` takes apart without dividing first.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorRing α] (b : Machine α)

/-- A double-double with the sign of `x`. -/
def ddSigned (x m : DD α) : DD α := if x.hi < 0 then ddNeg m else m
/-- The logarithm of either set. -/
def ddLogK (full : Bool) (x : DD α) : DD α := if full then b.fullLog x else b.leanLog x

def ddAsinhArg (a : DD α) : DD α := b.ddAddPos (b.ddSqrt (b.ddAddOne (b.ddSqr a) 1)) a
def ddAcoshArg (x : DD α) : DD α := b.ddAddPos x (b.ddSqrt (b.ddMul (b.ddAddBigOne x (-1)) (b.ddAddBigOne x 1)))
def ddAsinh (full : Bool) (x : DD α) : DD α := ddSigned x (b.ddLogK full (b.ddAsinhArg (ddSigned x x)))
def ddAcosh (full : Bool) (x : DD α) : DD α := b.ddLogK full (b.ddAcoshArg x)

/-- `log_reduce(n, d)`: s = (n − C·d)/(n + C·d), C = c·2^m for the table's c nearest (n/d)/2^m. -/
def ddRatioRest (n d : DD α) : DD α :=
  let r := b.rnd (n.hi / d.hi)
  let c := (b.logPoint r : α) / 128 * 2 ^ logScale r
  let p := b.twoProd c d.hi
  let u := b.twoSum n.hi (-p.hi)
  let v := b.twoSum n.hi p.hi
  let w := b.rnd (p.lo + b.prod 90 c d.lo)
  b.ddDiv (b.twoSum u.hi (b.rnd (u.lo + b.rnd (n.lo - w)))) (b.fastTwoSum v.hi (b.rnd (v.lo + b.rnd (n.lo + w))))
def ddRatioLog (full : Bool) (n d : DD α) : DD α :=
  let r := b.rnd (n.hi / d.hi)
  if full then b.fullLogOf (logScale r) (b.ddRatioRest n d) (b.logTable (b.logPoint r).toNat)
  else b.leanLogOf (logScale r) (b.ddRatioRest n d) (b.logTable (b.logPoint r).toNat)
/-- `times_sign(v, 0.5·sign)`. -/
def ddHalf (x v : DD α) : DD α :=
  let s : α := if x.hi < 0 then -1 / 2 else 1 / 2
  ⟨b.rnd (v.hi * s), b.rnd (v.lo * s)⟩
def ddAtanh (full : Bool) (x : DD α) : DD α :=
  let a := ddSigned x x
  b.ddHalf x (b.ddRatioLog full (b.ddAddOne a 1) (b.ddAddOne (ddNeg a) 1))

/-- The bounds: the logarithm's plus its argument's error, and atanh's of twice the value, halved. -/
def ddLogPlus (Abs Per K v : α) : α := b.rnd (b.ddLogBound Abs Per v + K)
def ddAtanhBound (Abs Per K R C v : α) : α := b.rnd (b.rnd (b.rnd (b.rnd (b.ddLogBound Abs Per (2 * v) + K) + R) * (1 / 2)) * C)
end Machine

/-! ## The arguments -/

/-- √(1 + a²) + a, within 13·U² of itself. -/
theorem ddAsinhArg_err (b : Build) {a : DD ℝ} (o : a.Ok) (a₀ : 0 ≤ a.hi) (n : a = ⟨0, 0⟩ ∨ 2 ^ (-299 : ℤ) ≤ |a.hi|) :
    RelDD (b.ddAsinhArg a) (√(1 + a.val ^ 2) + a.val) 13 := by
  obtain ⟨s₁, s₂, s₃, -⟩ := ddSqr_rel b o n
  have v₀ := DD.val_nonneg o a₀
  have q₀ := sq_nonneg a.val
  have c := RelDD.addOne b s₁ s₂ q₀ (k := 6.1) (by norm_num) (s₃.trans (by have := U_pos; gcongr; linarith))
  have r := c.sqrt b (by norm_num) (le_trans (by norm_num) (by linarith : 1 ≤ 1 + a.val ^ 2))
  have S₀ := r.pos
  have rh : 0 ≤ (b.ddSqrt (b.ddAddOne (b.ddSqr a) 1)).hi := by linarith [(r.bounds (by norm_num)).2.2.1]
  refine (RelDD.addPos b r.ok o rh a₀ (by linarith) (k := 9.39) (by norm_num) ?_).mono (by norm_num)
  rw [sub_self, abs_zero, add_zero]
  refine r.err.trans ?_
  have := U_pos
  gcongr
  · norm_num
  · linarith

/-- What is known of an argument past 1. -/
theorem past_one_bounds {x : DD ℝ} (o : x.Ok) (h : 1 < x.hi) : 1 + 2 * U ≤ x.hi ∧ 0.49999 * (x.hi - 1) ≤ x.val - 1 ∧ x.val ≤ 1.0000001 * x.hi
    ∧ 0.9999999 * x.hi ≤ x.val := by
  have p := o.hi.past_one h
  have l := abs_le.1 o.small
  rw [abs_of_pos (by linarith)] at l
  have v : x.val = x.hi + x.lo := rfl
  rw [v]
  rw [U_val] at *
  refine ⟨p, by linarith [l.1], by linarith [l.2], by linarith [l.1]⟩

/-- x + √(x² − 1) past 1, within 10·U² of itself. -/
theorem ddAcoshArg_err (b : Build) {x : DD ℝ} (o : x.Ok) (h : 1 < x.hi) : RelDD (b.ddAcoshArg x) (x.val + √(x.val ^ 2 - 1)) 10 := by
  have one := isDouble_one
  have U₀ := U_pos
  obtain ⟨p₁, p₂, p₃, p₄⟩ := past_one_bounds o h
  have xa : |x.hi| = x.hi := abs_of_pos (by linarith)
  have na : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have lead : ∀ {y : ℝ}, |y| = 1 → Leads x.hi y := fun e => .inl (by rw [e, xa]; exact h.le)
  have low : U / 3 ≤ x.val - 1 := by linarith
  -- the two factors
  have P : RelDD (b.ddAddBigOne x (-1)) (x.val - 1) 6.05 := by
    rw [b.ddAddBigOne_eq o one.neg (lead na)]
    rcases le_total x.hi 2 with h2 | h2
    · obtain ⟨c₁, c₂⟩ := b.ddAddOne_cancel o one.neg (by rw [xa]; linarith) (by rw [xa]; linarith) (by rw [na]; norm_num)
        (by rw [xa, abs_of_pos (by linarith)]; linarith) (by rw [na, abs_of_pos (by linarith)]; linarith)
      refine ⟨c₁, by linarith, ?_⟩
      rw [c₂, show x.val + -1 - (x.val - 1) = 0 by ring, abs_zero]
      have : 0 ≤ x.val - 1 := by linarith
      positivity
    · obtain ⟨c₁, c₂⟩ := b.ddAddOne_err o one.neg (by
        rw [xa, na, abs_of_pos (by linarith)]; linarith [Build.slack_pos])
      rw [xa, na] at c₂
      refine ⟨c₁, by linarith, ?_⟩
      rw [show x.val - 1 = x.val + -1 by ring]
      refine c₂.trans ?_
      have : U * U * (x.hi + 1) ≤ U * U * (3.001 * (x.val + -1)) := by gcongr; linarith
      have : 0 ≤ U * U * (x.val + -1) := mul_nonneg (by positivity) (by linarith)
      linarith
  have Q : RelDD (b.ddAddBigOne x 1) (x.val + 1) 2.02 := by
    rw [b.ddAddBigOne_eq o one (lead abs_one)]
    have c := RelDD.addOne b o (by linarith) (by linarith : 0 ≤ x.val) (k := 0) (by norm_num) (by simp)
    rw [add_comm (1 : ℝ)] at c; exact c.mono (by norm_num)
  have e : (x.val - 1) * (x.val + 1) = x.val ^ 2 - 1 := by ring
  have big : 1 / 2 ^ 250 ≤ (x.val - 1) * (x.val + 1) := by
    calc (1 : ℝ) / 2 ^ 250 ≤ U / 3 * 1 := by rw [U_val]; norm_num
      _ ≤ _ := by gcongr <;> linarith
  have M := P.mul b Q (by norm_num) (by norm_num) big
  have R := M.sqrt b (by norm_num) big
  rw [e] at R
  have S₀ := R.pos
  have Sx : √(x.val ^ 2 - 1) ≤ x.val := sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  have rh := (R.bounds (by norm_num)).2.2.1
  refine (RelDD.addPos b o R.ok (by linarith) (by linarith) (by linarith) (k := 6.9) (by norm_num) ?_).mono (by norm_num)
  rw [sub_self, abs_zero, zero_add]
  refine R.err.trans ?_
  have : U * U * √(x.val ^ 2 - 1) ≤ U * U * (1 / 2 * (x.val + √(x.val ^ 2 - 1))) := by gcongr; linarith
  have : 0 ≤ U * U * (x.val + √(x.val ^ 2 - 1)) := mul_nonneg (by positivity) (by linarith)
  linarith

theorem ddAcoshArg_one (b : Build) : b.ddAcoshArg ⟨1, 0⟩ = ⟨1, 0⟩ := by
  have z := b.rnd_zero
  have o := b.rnd_eq isDouble_one
  have n : b.rnd (-1) = -1 := b.rnd_eq isDouble_one.neg
  have p : ∀ n (y : ℝ), b.prod n 0 y = 0 := fun n y => by unfold Machine.prod; simp [z]
  have a₁ : b.ddAddBigOne ⟨1, 0⟩ (-1) = ⟨0, 0⟩ := by simp [Machine.ddAddBigOne, Machine.fastTwoSum, z, n]
  have m : ∀ y, b.ddMul ⟨0, 0⟩ y = ⟨0, 0⟩ := fun y => by simp [Machine.ddMul, Machine.twoProd, Machine.fastTwoSum, p, z]
  have s : b.ddSqrt ⟨0, 0⟩ = ⟨0, 0⟩ := ddSqrt_zero b rfl
  unfold Machine.ddAcoshArg
  rw [a₁, m, s]
  simp [Machine.ddAddPos, Machine.twoSum, Machine.fastTwoSum, z, o]

/-! ## The quotient's logarithm -/

set_option maxHeartbeats 4000000 in
/-- The numerator and the denominator of `log_reduce(n, d)`'s quotient: n − C·d and n + C·d within 9.2 and 11.3 units of
2^-106·n. -/
theorem ddRatioRest_parts (b : Build) {n d : DD ℝ} (on : n.Ok) (od : d.Ok) (n₁ : 0.99 ≤ n.hi) (n₂ : n.hi ≤ 2.01)
    (d₁ : 1 / 2 ^ 56 ≤ d.hi) (d₂ : d.hi ≤ 1.01 * n.hi) :
    ∃ N D : DD ℝ, b.ddRatioRest n d = b.ddDiv N D ∧ N.Ok ∧ D.Ok
      ∧ |N.val - (n.val - ((b.logPoint (b.rnd (n.hi / d.hi)) : ℤ) : ℝ) / 128 * 2 ^ Machine.logScale (b.rnd (n.hi / d.hi)) * d.val)|
        ≤ 9.2 / 2 ^ 106 * n.hi
      ∧ |D.val - (n.val + ((b.logPoint (b.rnd (n.hi / d.hi)) : ℤ) : ℝ) / 128 * 2 ^ Machine.logScale (b.rnd (n.hi / d.hi)) * d.val)|
        ≤ 11.3 / 2 ^ 106 * n.hi := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  have one := isDouble_one
  have dp : 0 < d.hi := lt_of_lt_of_le (by positivity) d₁
  have np : 0 < n.hi := by linarith
  -- the quotient of the high parts, its exponent and the table's point
  have q₀ : 0 < n.hi / d.hi := by positivity
  have q₁ : 0.98 ≤ n.hi / d.hi := by rw [le_div_iff₀ dp]; linarith
  have q₂ : n.hi / d.hi ≤ 2 ^ 58 := by
    rw [div_le_iff₀ dp]
    calc n.hi ≤ 2 ^ 58 * (1 / 2 ^ 56) := by norm_num; linarith
      _ ≤ _ := by gcongr
  have re := b.rnd_err_normal (x := n.hi / d.hi) (by
    rw [abs_of_pos q₀]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ)).trans (by norm_num at q₁ ⊢; linarith))
  rw [abs_of_pos q₀] at re
  set r := b.rnd (n.hi / d.hi) with hr
  obtain ⟨re₁, re₂⟩ := abs_le.1 re
  have rG : |r * d.hi - n.hi| ≤ U * n.hi := by
    have e : r * d.hi - n.hi = (r - n.hi / d.hi) * d.hi := by field_simp
    rw [e, abs_mul, abs_of_pos dp]
    calc _ ≤ U * (n.hi / d.hi) * d.hi := by gcongr
      _ = _ := by field_simp
  have r₀ : 0.97 ≤ r := by rw [hU] at re₁; linarith
  have r₁ : r ≤ 2 ^ 59 := by rw [hU] at re₂; norm_num at q₂ ⊢; linarith
  obtain ⟨f₁, f₂, j₁, j₂, j₃⟩ := logScale_spec b (by linarith : 0 < r)
  obtain ⟨l₁, l₂, l₃⟩ := logTable_near b (j := (b.logPoint r).toNat) (by omega) (by omega)
  have jz : (((b.logPoint r).toNat : ℕ) : ℝ) = ((b.logPoint r : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [jz] at l₁ l₂ l₃
  have P₀ : (0 : ℝ) < 2 ^ Machine.logScale r := by positivity
  have m₁ : -1 ≤ Machine.logScale r ∧ Machine.logScale r ≤ 60 := by
    constructor
    · by_contra hc
      have : (2 : ℝ) ^ Machine.logScale r ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [div_lt_iff₀ P₀] at f₂; norm_num at this; linarith
    · by_contra hc
      have : (2 : ℝ) ^ (61 : ℤ) ≤ 2 ^ Machine.logScale r := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [le_div_iff₀ P₀] at f₁; norm_num at this r₁; linarith
  set m := Machine.logScale r with hm
  set c := ((b.logPoint r : ℤ) : ℝ) / 128 with hc
  have c₁ : 0.75 ≤ c := by
    have : (96 : ℝ) ≤ (b.logPoint r : ℤ) := by exact_mod_cast j₁
    rw [hc]; linarith
  have c₂ : c ≤ 1.5 := by
    have : ((b.logPoint r : ℤ) : ℝ) ≤ 192 := by exact_mod_cast j₂
    rw [hc]; linarith
  set φ' := r / 2 ^ m with hφ'
  -- C·d against n, in units of n's high part
  have dC : IsDouble (c * 2 ^ m) := by
    have e : c * 2 ^ m = ((b.logPoint r : ℤ) : ℝ) * 2 ^ (m - 7) := by
      rw [hc, zpow_sub₀ (by norm_num)]; norm_num; ring
    rw [e]; exact isDouble_of_le (by rw [abs_of_nonneg (by omega)]; omega) (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ m * d.hi := ⟨_, rfl⟩
  have K₀ : 0 < K := by rw [hK]; positivity
  have FK : φ' * K = r * d.hi := by rw [hφ', hK]; field_simp
  have F₁ : |φ' * K - n.hi| ≤ U * n.hi := by rw [FK]; exact rG
  have F₂ : |c * K - φ' * K| ≤ 1 / 256 * K := by
    rw [← sub_mul, abs_mul, abs_of_pos K₀, abs_sub_comm]; gcongr
  have K₁ : 0.75 * K ≤ φ' * K := by gcongr; linarith
  obtain ⟨X, hX⟩ : ∃ X, X = c * 2 ^ m * d.hi := ⟨_, rfl⟩
  have XK : X = c * K := by rw [hX, hK]; ring
  rw [← XK] at F₂
  set C := c * 2 ^ m with hC
  have C₀ : 0 < C := by rw [hC]; positivity
  set G := n.hi with hG
  rw [hU] at F₁
  obtain ⟨F₃, F₄⟩ := abs_le.1 F₁
  obtain ⟨F₅, F₆⟩ := abs_le.1 F₂
  have X₁ : |X - G| ≤ 0.00520834 * G := by rw [abs_le]; constructor <;> linarith
  obtain ⟨X₂, X₃⟩ := abs_le.1 X₁
  have X₀ : 0 < X := by linarith
  have η' : η ≤ 1e-11 * (1 / 2 ^ 106) * G := by
    rw [UU_val] at ηs
    have : 1e-12 * (1 / 2 ^ 106) ≤ 1e-11 * (1 / 2 ^ 106) * G := by norm_num; linarith
    linarith
  -- the products and the low parts
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec dC od.hi
  rw [← hX, abs_of_pos X₀, hU] at p₄ p₅
  rw [← hX] at p₃
  have nl := on.small
  have dl := od.small
  rw [abs_of_pos np, hU] at nl
  rw [abs_of_pos dp] at dl
  obtain ⟨t, ht⟩ : ∃ t, t = C * d.lo := ⟨_, rfl⟩
  have tb : |t| ≤ 1 / 9007199254740992 * X := by
    rw [ht, hX, abs_mul, abs_of_pos C₀, ← hU]
    calc C * |d.lo| ≤ C * (U * d.hi) := by gcongr
      _ = _ := by ring
  have pe := b.prod_err 90 C d.lo
  rw [← ht, hU] at pe
  set p := b.twoProd C d.hi
  set pr := b.prod 90 C d.lo
  have we := b.rnd_err (p.lo + pr)
  rw [hU] at we
  have wa := abs_add_le p.lo pr
  have pa : |pr| ≤ |t| + |pr - t| := by
    calc |pr| = |t + (pr - t)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  set w := b.rnd (p.lo + pr) with hw
  have dw : IsDouble w := b.rnd_double _
  have wb : |w| ≤ |p.lo + pr| + |w - (p.lo + pr)| := by
    calc |w| = |(p.lo + pr) + (w - (p.lo + pr))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have e₁ := (b.sum_err on.lo dw.neg).1
  rw [← sub_eq_add_neg, hU] at e₁
  have e₂ := abs_sub n.lo w
  obtain ⟨u₁, u₂, u₃⟩ := b.twoSum_spec on.hi p₁.neg
  obtain ⟨v₁, v₂, v₃⟩ := b.twoSum_spec on.hi p₁
  set E₁ := b.rnd (n.lo - w)
  have e₃ : |E₁| ≤ |n.lo - w| + |E₁ - (n.lo - w)| := by
    calc |E₁| = |(n.lo - w) + (E₁ - (n.lo - w))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  set u := b.twoSum n.hi (-p.hi)
  set v := b.twoSum n.hi p.hi
  have uh := u₁.hi_le
  have ul := u₁.small
  rw [u₂, ← sub_eq_add_neg, hU] at uh
  rw [hU] at ul
  have ud : |n.hi - p.hi| ≤ |X - G| + |p.hi - X| := by
    calc |n.hi - p.hi| = |-(X - G) + -(p.hi - X)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
  have e₄ := (b.sum_err u₁.lo (b.rnd_double _ : IsDouble E₁)).1
  rw [hU] at e₄
  have e₅ := abs_add_le u.lo E₁
  set E₂ := b.rnd (u.lo + E₁)
  have uv : u.hi + u.lo = n.hi - p.hi := by rw [← sub_eq_add_neg] at u₂; exact u₂
  have vv : v.hi + v.lo = n.hi + p.hi := v₂
  have pv : |p.hi + p.lo - X| ≤ η := p₃
  -- the numerator
  obtain ⟨N₁, N₂, -⟩ := b.twoSum_spec u₁.hi (b.rnd_double _ : IsDouble E₂)
  set N := b.twoSum u.hi E₂
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n.val - C * d.val := ⟨_, rfl⟩
  obtain ⟨Sg, hSg⟩ : ∃ Sg, Sg = n.val + C * d.val := ⟨_, rfl⟩
  have dv : C * d.val = X + t := by rw [hX, ht]; unfold DD.val; ring
  have nv : n.val = G + n.lo := rfl
  rw [dv, nv] at hν hSg
  have Nν : |N.val - ν| ≤ 9.2 / 2 ^ 106 * G := by
    have e : N.val - ν = (E₂ - (u.lo + E₁)) + (E₁ - (n.lo - w)) - (w - (p.lo + pr)) - (pr - t) - (p.hi + p.lo - X) := by
      rw [N₂, hν]; linarith
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
    norm_num at η' ⊢; linarith
  -- and the denominator
  have g₁ := (b.sum_err on.lo dw).1
  rw [hU] at g₁
  have g₂ := abs_add_le n.lo w
  set H₁ := b.rnd (n.lo + w)
  have g₃ : |H₁| ≤ |n.lo + w| + |H₁ - (n.lo + w)| := by
    calc |H₁| = |(n.lo + w) + (H₁ - (n.lo + w))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have vh := v₁.hi_le
  have vl := v₁.small
  have pu : |p.hi| ≤ X + |p.hi - X| := by
    calc |p.hi| = |X + (p.hi - X)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_pos X₀])
  have vu : |v.val| ≤ G + |p.hi| := by
    rw [v₂]; exact (abs_add_le _ _).trans (by rw [abs_of_pos np])
  rw [hU] at vh vl
  have g₄ := (b.sum_err v₁.lo (b.rnd_double _ : IsDouble H₁)).1
  rw [hU] at g₄
  have g₅ := abs_add_le v.lo H₁
  set H₂ := b.rnd (v.lo + H₁)
  have g₆ : |H₂| ≤ |v.lo + H₁| + |H₂ - (v.lo + H₁)| := by
    calc |H₂| = |(v.lo + H₁) + (H₂ - (v.lo + H₁))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have ηG : η ≤ 1e-20 * G := by refine η'.trans ?_; norm_num; linarith
  have vhb : 1.99 * G ≤ v.hi := by
    have := (abs_le.1 p₄).1
    have := le_abs_self v.lo
    linarith
  have vhc : v.hi ≤ 2.0053 * G := by
    have := (abs_le.1 p₄).2
    have := neg_abs_le v.lo
    linarith
  obtain ⟨D₁, D₂, D₃⟩ := b.fastTwoSum_spec v₁.hi (b.rnd_double _ : IsDouble H₂) (Build.leads_of (by
    rw [abs_of_pos (by linarith : 0 < v.hi)]
    have := Build.slack_pos
    have := abs_nonneg v.hi
    norm_num at η' ⊢; linarith))
  set D := b.fastTwoSum v.hi H₂
  have DSg : |D.val - Sg| ≤ 11.3 / 2 ^ 106 * G := by
    have e : D.val - Sg = (H₂ - (v.lo + H₁)) + (H₁ - (n.lo + w)) + (w - (p.lo + pr)) + (pr - t) + (p.hi + p.lo - X) := by
      rw [D₂, hSg]; linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
    norm_num at η' ⊢; linarith
  refine ⟨N, D, rfl, N₁, D₁, ?_, ?_⟩
  · have e : n.val - C * d.val = ν := by rw [hν, dv, nv]
    rw [e]; exact Nν
  · have e : n.val + C * d.val = Sg := by rw [hSg, dv, nv]
    rw [e]; exact DSg

set_option maxHeartbeats 4000000 in
/-- **`log_reduce(n, d)`**: the logarithm of n/d without its quotient, within 12·U² past the kernel's bound. -/
theorem ddRatio_near (b : Build) (size : DdLogSize) {n d : DD ℝ} (on : n.Ok) (od : d.Ok) (n₁ : 0.99 ≤ n.hi) (n₂ : n.hi ≤ 2.01)
    (d₁ : 1 / 2 ^ 56 ≤ d.hi) (d₂ : d.hi ≤ 1.01 * n.hi) (full : Bool) :
    (b.ddRatioLog full n d).Ok ∧ |(b.ddRatioLog full n d).val - log (n.val / d.val)|
      ≤ size.Abs full + size.Per full * |(b.ddRatioLog full n d).hi| + 12 / 2 ^ 106 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  have one := isDouble_one
  have dp : 0 < d.hi := lt_of_lt_of_le (by positivity) d₁
  have np : 0 < n.hi := by linarith
  -- the quotient of the high parts, its exponent and the table's point
  have q₀ : 0 < n.hi / d.hi := by positivity
  have q₁ : 0.98 ≤ n.hi / d.hi := by rw [le_div_iff₀ dp]; linarith
  have q₂ : n.hi / d.hi ≤ 2 ^ 58 := by
    rw [div_le_iff₀ dp]
    calc n.hi ≤ 2 ^ 58 * (1 / 2 ^ 56) := by norm_num; linarith
      _ ≤ _ := by gcongr
  have re := b.rnd_err_normal (x := n.hi / d.hi) (by
    rw [abs_of_pos q₀]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ)).trans (by norm_num at q₁ ⊢; linarith))
  rw [abs_of_pos q₀] at re
  set r := b.rnd (n.hi / d.hi) with hr
  obtain ⟨re₁, re₂⟩ := abs_le.1 re
  have rG : |r * d.hi - n.hi| ≤ U * n.hi := by
    have e : r * d.hi - n.hi = (r - n.hi / d.hi) * d.hi := by field_simp
    rw [e, abs_mul, abs_of_pos dp]
    calc _ ≤ U * (n.hi / d.hi) * d.hi := by gcongr
      _ = _ := by field_simp
  have r₀ : 0.97 ≤ r := by rw [hU] at re₁; linarith
  have r₁ : r ≤ 2 ^ 59 := by rw [hU] at re₂; norm_num at q₂ ⊢; linarith
  obtain ⟨f₁, f₂, j₁, j₂, j₃⟩ := logScale_spec b (by linarith : 0 < r)
  obtain ⟨l₁, l₂, l₃⟩ := logTable_near b (j := (b.logPoint r).toNat) (by omega) (by omega)
  have jz : (((b.logPoint r).toNat : ℕ) : ℝ) = ((b.logPoint r : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [jz] at l₁ l₂ l₃
  have shape : b.ddRatioLog full n d = if full then b.fullLogOf (Machine.logScale r) (b.ddRatioRest n d) (b.logTable (b.logPoint r).toNat)
    else b.leanLogOf (Machine.logScale r) (b.ddRatioRest n d) (b.logTable (b.logPoint r).toNat) := rfl
  have P₀ : (0 : ℝ) < 2 ^ Machine.logScale r := by positivity
  have m₁ : -1 ≤ Machine.logScale r ∧ Machine.logScale r ≤ 60 := by
    constructor
    · by_contra hc
      have : (2 : ℝ) ^ Machine.logScale r ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [div_lt_iff₀ P₀] at f₂; norm_num at this; linarith
    · by_contra hc
      have : (2 : ℝ) ^ (61 : ℤ) ≤ 2 ^ Machine.logScale r := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [le_div_iff₀ P₀] at f₁; norm_num at this r₁; linarith
  set m := Machine.logScale r with hm
  set c := ((b.logPoint r : ℤ) : ℝ) / 128 with hc
  have c₁ : 0.75 ≤ c := by
    have : (96 : ℝ) ≤ (b.logPoint r : ℤ) := by exact_mod_cast j₁
    rw [hc]; linarith
  have c₂ : c ≤ 1.5 := by
    have : ((b.logPoint r : ℤ) : ℝ) ≤ 192 := by exact_mod_cast j₂
    rw [hc]; linarith
  set φ' := r / 2 ^ m with hφ'
  -- C·d against n, in units of n's high part
  have dC : IsDouble (c * 2 ^ m) := by
    have e : c * 2 ^ m = ((b.logPoint r : ℤ) : ℝ) * 2 ^ (m - 7) := by
      rw [hc, zpow_sub₀ (by norm_num)]; norm_num; ring
    rw [e]; exact isDouble_of_le (by rw [abs_of_nonneg (by omega)]; omega) (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ m * d.hi := ⟨_, rfl⟩
  have K₀ : 0 < K := by rw [hK]; positivity
  have FK : φ' * K = r * d.hi := by rw [hφ', hK]; field_simp
  have F₁ : |φ' * K - n.hi| ≤ U * n.hi := by rw [FK]; exact rG
  have F₂ : |c * K - φ' * K| ≤ 1 / 256 * K := by
    rw [← sub_mul, abs_mul, abs_of_pos K₀, abs_sub_comm]; gcongr
  have K₁ : 0.75 * K ≤ φ' * K := by gcongr; linarith
  obtain ⟨X, hX⟩ : ∃ X, X = c * 2 ^ m * d.hi := ⟨_, rfl⟩
  have XK : X = c * K := by rw [hX, hK]; ring
  rw [← XK] at F₂
  set C := c * 2 ^ m with hC
  have C₀ : 0 < C := by rw [hC]; positivity
  set G := n.hi with hG
  rw [hU] at F₁
  obtain ⟨F₃, F₄⟩ := abs_le.1 F₁
  obtain ⟨F₅, F₆⟩ := abs_le.1 F₂
  have X₁ : |X - G| ≤ 0.00520834 * G := by rw [abs_le]; constructor <;> linarith
  obtain ⟨X₂, X₃⟩ := abs_le.1 X₁
  have X₀ : 0 < X := by linarith
  have η' : η ≤ 1e-11 * (1 / 2 ^ 106) * G := by
    rw [UU_val] at ηs
    have : 1e-12 * (1 / 2 ^ 106) ≤ 1e-11 * (1 / 2 ^ 106) * G := by norm_num; linarith
    linarith
  -- the products and the low parts
  have nl := on.small
  have dl := od.small
  rw [abs_of_pos np, hU] at nl
  rw [abs_of_pos dp] at dl
  obtain ⟨t, ht⟩ : ∃ t, t = C * d.lo := ⟨_, rfl⟩
  have tb : |t| ≤ 1 / 9007199254740992 * X := by
    rw [ht, hX, abs_mul, abs_of_pos C₀, ← hU]
    calc C * |d.lo| ≤ C * (U * d.hi) := by gcongr
      _ = _ := by ring
  obtain ⟨N, D, eND, N₁, D₁, Nν, DSg⟩ := ddRatioRest_parts b on od n₁ n₂ d₁ d₂
  rw [← hr, ← hm, ← hc, ← hC] at Nν DSg
  rw [show b.ddRatioRest n d = b.ddDiv N D from eND] at shape
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n.val - C * d.val := ⟨_, rfl⟩
  obtain ⟨Sg, hSg⟩ : ∃ Sg, Sg = n.val + C * d.val := ⟨_, rfl⟩
  rw [← hν] at Nν
  rw [← hSg] at DSg
  have dv : C * d.val = X + t := by rw [hX, ht]; unfold DD.val; ring
  have nv : n.val = G + n.lo := rfl
  rw [dv, nv] at hν hSg
  -- the quotient
  have Nb : |N.val| ≤ 0.0053 * G := by
    have : |ν| ≤ 0.00521 * G := by
      rw [hν]
      have := abs_add_le (G - X) (n.lo - t)
      have e : G + n.lo - (X + t) = (G - X) + (n.lo - t) := by ring
      rw [e]; refine this.trans ?_
      have : |n.lo - t| ≤ |n.lo| + |t| := abs_sub _ _
      rw [abs_sub_comm] at X₁; linarith
    have := abs_sub_abs_le_abs_sub N.val ν
    norm_num at Nν ⊢; linarith
  have Nh := N₁.hi_le
  rw [hU] at Nh
  have Dv : 1.98 * G ≤ D.val ∧ D.val ≤ 2.02 * G := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 DSg
    obtain ⟨a₃, a₄⟩ := abs_le.1 tb
    obtain ⟨a₅, a₆⟩ := abs_le.1 nl
    rw [hSg] at a₁ a₂
    constructor <;> norm_num at * <;> linarith
  have Dh := DD.hi_bounds D₁ (by linarith)
  have Dha : |D.hi| = D.hi := abs_of_pos (by linarith)
  have quot : (b.ddDiv N D).Ok ∧ |(b.ddDiv N D).val * D.val - N.val| ≤ 0.12 / 2 ^ 106 * G := by
    rcases le_total |N.hi| (1 / 2 ^ 200) with h | h
    · obtain ⟨t₁, t₂⟩ := b.ddDiv_small N₁ D₁ h (by rw [Dha]; linarith) (by rw [Dha]; linarith)
      refine ⟨t₁, (abs_sub _ _).trans ?_⟩
      have t₃ := abs_mul_le t₂ (by rw [abs_of_pos (by linarith)]; exact Dv.2 : |D.val| ≤ 2.02 * G)
      have t₄ := N₁.val_le
      rw [hU] at t₄
      have a := abs_nonneg N.hi
      have c : (1 : ℝ) / 2 ^ 190 * (2.02 * G) + (1 + 1 / 9007199254740992) * (1 / 2 ^ 200) ≤ 0.12 / 2 ^ 106 * G := by
        norm_num; linarith
      linarith
    · have small₁ : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 2 ^ 200 := by
        rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have big₁ : (5 : ℝ) ≤ 2 ^ (400 : ℤ) := by
        calc (5 : ℝ) ≤ 2 ^ (3 : ℤ) := by norm_num
          _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      obtain ⟨t₁, t₂⟩ := b.ddDiv_err N₁ D₁ (.inr (small₁.trans h))
        (by rw [Dha]; exact small₁.trans (by norm_num; linarith)) (by rw [Dha]; exact le_trans (by linarith) big₁)
      rw [UU_val] at t₂
      have h' : |N.hi| ≤ 0.00531 * G := by linarith
      refine ⟨t₁, t₂.trans ?_⟩
      calc 21.5 * (1 / 2 ^ 106) * |N.hi| ≤ 21.5 * (1 / 2 ^ 106) * (0.00531 * G) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨t₁, t₂⟩ := quot
  set S := (b.ddDiv N D).val
  have Sb : |S| ≤ 0.0027 := by
    have h₁ : |S * D.val| ≤ |N.val| + |S * D.val - N.val| := by
      calc |S * D.val| = |N.val + (S * D.val - N.val)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_of_pos (by linarith : 0 < D.val)] at h₁
    have h₃ : |S| * (1.98 * G) ≤ |S| * D.val := by gcongr; exact Dv.1
    have h₄ : |S| * G ≤ 0.0027 * G := by linarith only [h₁, h₃, Nb, t₂, np]
    exact le_of_mul_le_mul_right h₄ np
  have Sg₀ : 1.98 * G ≤ Sg := by
    obtain ⟨a₃, a₄⟩ := abs_le.1 tb
    obtain ⟨a₅, a₆⟩ := abs_le.1 nl
    rw [hSg]; linarith only [a₃, a₅, X₂, X₃, np]
  have key : |S * Sg - ν| ≤ 9.4 / 2 ^ 106 * G := by
    have e : S * Sg - ν = (S * D.val - N.val) - S * (D.val - Sg) + (N.val - ν) := by ring
    have h₁ : |S * (D.val - Sg)| ≤ 0.0027 * (11.3 / 2 ^ 106 * G) := abs_mul_le Sb DSg
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith only [t₂, h₁, Nν, np]
  -- the exact reduced argument
  have dl' := abs_le.1 dl
  have nl' := abs_le.1 nl
  have dv₀ : 0 < d.val := by
    have : d.val = d.hi + d.lo := rfl
    rw [this]; rw [U_val] at dl'; linarith [dl'.1]
  obtain ⟨Kd, hKd⟩ : ∃ Kd, Kd = d.val * 2 ^ m := ⟨_, rfl⟩
  have KdK : |Kd - K| ≤ U * K := by
    rw [hKd, hK]
    have e : d.val * 2 ^ m - 2 ^ m * d.hi = d.lo * 2 ^ m := by unfold DD.val; ring
    rw [e, abs_mul, abs_of_pos P₀]
    calc |d.lo| * 2 ^ m ≤ U * d.hi * 2 ^ m := by gcongr
      _ = _ := by ring
  rw [hU] at KdK
  obtain ⟨k₁, k₂⟩ := abs_le.1 KdK
  have Kd₀ : 0 < Kd := by rw [hKd]; positivity
  set φ := n.val / Kd with hφ
  have φK : φ * Kd = n.val := by rw [hφ]; field_simp
  have nv' : n.val = G + n.lo := rfl
  have Fb : 0.75 * K ≤ φ' * K ∧ φ' * K < 1.5 * K := ⟨K₁, by
    have : φ' < 1.5 := lt_of_lt_of_le f₂ (by norm_num)
    nlinarith⟩
  have φ₁ : 0.7499 ≤ φ := by
    rw [hφ, le_div_iff₀ Kd₀]; linarith only [Fb.1, F₃, F₄, k₂, nl'.1, np, nv', K₀]
  have φ₂ : φ ≤ 1.5001 := by
    rw [hφ, div_le_iff₀ Kd₀]; linarith only [Fb.2, F₃, F₄, k₁, nl'.2, np, nv', K₀]
  have τe : (φ - c) / (φ + c) = ν / Sg := by
    have hC' : C * d.val = c * Kd := by rw [hC, hKd]; ring
    rw [hν, hSg, ← nv', ← dv, hC', hφ]
    have : n.val + c * Kd ≠ 0 := by
      have : 0 < n.val + c * Kd := by rw [nv']; nlinarith [nl'.1]
      exact this.ne'
    field_simp
  have Sgp : 0 < Sg := by linarith
  have νb : |ν| ≤ 0.002612 * Sg := by
    rw [hν, hSg]
    obtain ⟨a₃, a₄⟩ := abs_le.1 tb
    rw [abs_le]; constructor <;> linarith only [a₃, a₄, nl'.1, nl'.2, X₂, X₃, np]
  have hσ : |(φ - c) / (φ + c)| ≤ 0.002612 := by
    rw [τe, abs_div, abs_of_pos Sgp, div_le_iff₀ Sgp]; exact νb
  have hs : |S - (φ - c) / (φ + c)| ≤ 4.75 / 2 ^ 106 := by
    rw [τe]
    have e : S - ν / Sg = (S * Sg - ν) / Sg := by field_simp
    rw [e, abs_div, abs_of_pos Sgp, div_le_iff₀ Sgp]
    have : 4.75 / 2 ^ 106 * (1.98 * G) ≤ 4.75 / 2 ^ 106 * Sg := by gcongr
    linarith only [key, this, np]
  have Sl : |S| ≤ 0.0026121 := by
    have := abs_sub_abs_le_abs_sub S ((φ - c) / (φ + c))
    norm_num at hs ⊢; linarith
  have hx : log (n.val / d.val) = m * log 2 + log φ := by
    have : n.val / d.val = φ * 2 ^ m := by rw [hφ, hKd]; field_simp
    rw [this, log_mul (by linarith) P₀.ne', log_zpow]; ring
  have i : LogInput m (b.ddDiv N D) (b.logTable (b.logPoint r).toNat) (log c) := by
    refine ⟨?_, t₁, Sl, l₁, l₂, l₃.imp (fun h => ⟨h.1, ?_⟩) id⟩
    · have : |m| ≤ 60 := abs_le.2 ⟨by omega, by omega⟩
      rw [← Int.cast_abs]
      exact le_trans (by exact_mod_cast this : ((|m| : ℤ) : ℝ) ≤ 60) (by norm_num)
    · have : b.logPoint r = 128 := by have := h.2; omega
      rw [hc, this]; norm_num
  obtain ⟨⟨A₁, P₁⟩, A₂, P₂⟩ := (⟨size.hLean, size.hFull⟩ : _ ∧ _)
  rw [shape]
  have U₀' := U_pos
  cases full
  · obtain ⟨o₁, o₂⟩ := leanLogOf_err b i
    rw [UU_val] at o₂
    have hh := o₁.hi_near
    refine ⟨o₁, (logOf_shift (E := 1.25e-7 * U) (P := 14.5) φ₁ φ₂ c₁ hσ (g := 4.75) (by norm_num) hs hx
      (by rw [show (14.5 : ℝ) / 2 ^ 106 = 14.5 * (1 / 2 ^ 106) by ring]; exact o₂)
      (hh.trans (by gcongr; norm_num)) (by rw [U_val]; norm_num) (by norm_num) (by norm_num)).trans ?_⟩
    have H := abs_nonneg (b.leanLogOf m (b.ddDiv N D) (b.logTable (b.logPoint r).toNat)).hi
    simp only [Bool.false_eq_true, ite_false]
    have : 1.444 * 14.5 / 2 ^ 106 * |(b.leanLogOf m (b.ddDiv N D) (b.logTable (b.logPoint r).toNat)).hi|
        ≤ size.Per false * |(b.leanLogOf m (b.ddDiv N D) (b.logTable (b.logPoint r).toNat)).hi| := by
      gcongr; linarith
    rw [U_val] at A₁ ⊢; linarith
  · obtain ⟨o₁, o₂⟩ := fullLogOf_err b i
    have hh := o₁.hi_near
    refine ⟨o₁, (logOf_shift (E := 3.5 / 2 ^ 106) (P := 7.8) φ₁ φ₂ c₁ hσ (g := 4.75) (by norm_num) hs hx o₂
      (hh.trans (by gcongr; norm_num)) (by norm_num) (by norm_num) (by norm_num)).trans ?_⟩
    have H := abs_nonneg (b.fullLogOf m (b.ddDiv N D) (b.logTable (b.logPoint r).toNat)).hi
    simp only [ite_true]
    have : 1.444 * 7.8 / 2 ^ 106 * |(b.fullLogOf m (b.ddDiv N D) (b.logTable (b.logPoint r).toNat)).hi|
        ≤ size.Per true * |(b.fullLogOf m (b.ddDiv N D) (b.logTable (b.logPoint r).toNat)).hi| := by
      gcongr; linarith
    linarith

end Libq
