module

public import Libq.AtanDouble
public import Libq.DDInvHypRes

/-!
# atan and atan2 of the double-double tier

`atan_reduce`, `lean::angle`, `full::angle`, `kernels::atan` and `kernels::atan2` (include/q/math/detail/dd.hpp): with c = j/64
nearest n/d, atan(n/d) = atan c + atan t, t = (n − c·d)/(d + c·n), and the angle of the octant is the table's base plus or
minus atan t.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `consts::Angle`: in octant `oct`, at j, the angle atan(j/64), π/2 − it, π − it or π/2 + it at scale 2^136. -/
def angleFixed (oct j : ℕ) : ℤ :=
  let e := atanFixed 136 ((j : ℤ) * 2 ^ 130)
  if oct = 0 then e else if oct = 1 then piQ 135 - e else if oct = 2 then piQ 136 - e else piQ 135 + e

/-- The value of an entry. -/
noncomputable def angleVal (oct j : ℕ) : ℝ :=
  let a := arctan ((j : ℝ) / 64)
  if oct = 0 then a else if oct = 1 then π / 2 - a else if oct = 2 then π - a else π / 2 + a

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

def angleTable (oct j : ℕ) : DD α := b.ofFixed (angleFixed oct j) 136

/-- `atan_reduce`'s step: j, the nearest integer to 64·q0. -/
def atanStep (q0 : α) : ℤ := b.nint (b.rnd (q0 * 64))

/-- `atan_reduce`'s t = (n − c·d)/(d + c·n), c = j/64: the high parts' products exact, the low parts summed in double. -/
def ddAtanT (n d : DD α) (j : ℤ) : DD α :=
  let c : α := (j : α) / 64
  let p := b.twoProd c d.hi
  let r := b.twoProd c n.hi
  let u := b.twoSum n.hi (-p.hi)
  let s := b.fastTwoSum d.hi r.hi
  let num := b.twoSum u.hi (b.rnd (u.lo + b.rnd (n.lo - b.rnd (p.lo + b.prod 62 c d.lo))))
  let den := b.fastTwoSum s.hi (b.rnd (s.lo + b.rnd (b.rnd (d.lo + r.lo) + b.prod 63 c n.lo)))
  b.ddDiv num den

/-- `lean_atan_c` from index 1 and `full_atan_c` from index 4: ±1/(2k + 1). -/
def leanAtanCoef (k : ℕ) : α := b.rnd ((-1) ^ (k + 1) / ((2 * k + 1 : ℕ) : α))
def fullAtanCoef (k : ℕ) : α := b.rnd ((-1) ^ k / ((2 * k + 1 : ℕ) : α))

/-- `times_sign`. -/
def ddTimesSign (x : DD α) (s : α) : DD α := ⟨x.hi * s, x.lo * s⟩

/-- `lean::angle`: base ± (t + T), T = −th·zh·P(zh) in double. -/
def leanAngle (t base : DD α) (side : α) : DD α :=
  let th := t.hi
  let zh := b.rnd (th * th)
  let s := b.fastTwoSum base.hi (side * th)
  b.fastTwoSum s.hi (b.rnd (b.rnd (s.lo + base.lo)
    + side * b.rnd (t.lo - b.prod 64 (b.rnd (th * zh)) (b.horner b.leanAtanCoef zh 5 1))))

/-- `full::angle`: atan t = t + t·z·(−1/3 + z·(1/5 + z·(−1/7 + z·T))) in double-double but for T, T = 1/9 − z/11 + z²/13 − z³/15. -/
def fullAngle (t base : DD α) (side : α) : DD α :=
  let z := b.ddSqr t
  let p := b.ddAddBigOne (ddNeg (b.ddInv 7)) (b.rnd (z.hi * b.horner b.fullAtanCoef z.hi 4 4))
  let p := b.ddAddBig (b.ddInv 5) (b.ddMul z p)
  let p := b.ddAddBig (ddNeg (b.ddInv 3)) (b.ddMul z p)
  b.ddAddBig base (ddTimesSign (b.ddAddBig t (b.ddMul (b.ddMul t z) p)) side)

def ddAngle (full : Bool) (t base : DD α) (side : α) : DD α :=
  if full then b.fullAngle t base side else b.leanAngle t base side

/-- `Set::angle(atan_reduce(n, d, q0, oct))`. -/
def ddOctant (full : Bool) (n d : DD α) (q0 : α) (oct : ℕ) : DD α :=
  let j := b.atanStep q0
  b.ddAngle full (b.ddAtanT n d j) (b.angleTable oct j.toNat) (if oct = 1 ∨ oct = 2 then -1 else 1)

/-- `kernels::atan`. -/
def ddAtan (full : Bool) (x : DD α) : DD α :=
  let sign : α := if x.hi < 0 then -1 else 1
  let a := ddTimesSign x sign
  ddTimesSign (if a.hi ≤ 1 then b.ddOctant full a ⟨1, 0⟩ a.hi 0 else b.ddOctant full ⟨1, 0⟩ a (b.rnd (1 / a.hi)) 1) sign

/-- `kernels::atan2`. -/
def ddAtan2 (full : Bool) (y x : DD α) : DD α :=
  let sign : α := if y.hi < 0 then -1 else 1
  let ay := ddTimesSign y sign
  let ax := ddTimesSign x (if x.hi < 0 then -1 else 1)
  let n := if ax.hi < ay.hi then ax else ay
  let d := if ax.hi < ay.hi then ay else ax
  if d.hi = 0 then ⟨0, 0⟩
  else ddTimesSign (b.ddOctant full n d (b.rnd (n.hi / d.hi)) (2 * (if x.hi < 0 then 1 else 0) + (if ax.hi < ay.hi then 1 else 0)))
    sign

end Machine

/-! ## The table -/

theorem angleFixed_zero : angleFixed 0 0 = 0 := by
  unfold angleFixed atanFixed
  simp [roundedDiv_zero, nearDiv, truncDiv, atanEighths_zero, atanSeries_zero]

theorem angleTable_zero (b : Build) : b.angleTable 0 0 = ⟨0, 0⟩ := by
  unfold Machine.angleTable
  rw [angleFixed_zero]
  simp [Machine.ofFixed, Machine.fastTwoSum, b.rnd_zero]

/-- **Every entry** within 3.2·2^-105 of its angle. -/
theorem angleTable_near (b : Build) {oct j : ℕ} (hj : j ≤ 64) :
    (b.angleTable oct j).Near (angleVal oct j) (3.2 / 2 ^ 105) := by
  have P : (0 : ℝ) < 2 ^ 136 := by positivity
  have hτ : |(j : ℝ) / 64| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact_mod_cast (by omega : j ≤ 64)
  have te : |(((j : ℤ) * 2 ^ 130 : ℤ) : ℝ) - (j : ℝ) / 64 * 2 ^ 136| ≤ 0 :=
    le_of_eq (by rw [abs_eq_zero, sub_eq_zero]; push_cast; ring)
  have e := atanFixed_err (S := 136) (by norm_num) (by norm_num) hτ (by norm_num) te
  have p₁ := piQ_err 135
  have p₂ := piQ_err 136
  have a₀ : 0 ≤ arctan ((j : ℝ) / 64) := arctan_nonneg.2 (by positivity)
  have a₁ : arctan ((j : ℝ) / 64) ≤ π / 4 := by rw [← arctan_one]; exact arctan_le_arctan_iff.2 (le_of_abs_le hτ)
  have π₁ := pi_lt_d4; have π₀ := pi_gt_d4
  have scale : ∀ y : ℤ, ∀ w : ℝ, |(y : ℝ) - w * 2 ^ 136| ≤ 6 → |(y : ℝ) / 2 ^ 136 - w| ≤ 6 / 2 ^ 136 := fun y w h => by
    rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, mul_comm]; exact h
  have h135 : |(piQ 135 : ℝ) - π / 2 * 2 ^ 136| ≤ 1 := by
    rw [show π / 2 * 2 ^ 136 = π * 2 ^ 135 by ring]; exact p₁
  refine near_fixed b (by norm_num) (δ := 6 / 2 ^ 136) (V := 3.1416) (scale _ _ ?_) ?_ (by norm_num)
  · unfold angleFixed angleVal
    dsimp only
    split_ifs
    · linarith
    · push_cast
      calc _ = |((piQ 135 : ℝ) - π / 2 * 2 ^ 136) - ((atanFixed 136 ((j : ℤ) * 2 ^ 130) : ℝ) - arctan ((j : ℝ) / 64) * 2 ^ 136)| := by
            congr 1; ring_nf
        _ ≤ _ := abs_sub _ _
        _ ≤ 1 + (0 + 5) := add_le_add h135 e
        _ = 6 := by norm_num
    · push_cast
      calc _ = |((piQ 136 : ℝ) - π * 2 ^ 136) - ((atanFixed 136 ((j : ℤ) * 2 ^ 130) : ℝ) - arctan ((j : ℝ) / 64) * 2 ^ 136)| := by
            congr 1; ring_nf
        _ ≤ _ := abs_sub _ _
        _ ≤ 1 + (0 + 5) := add_le_add p₂ e
        _ = 6 := by norm_num
    · push_cast
      calc _ = |((piQ 135 : ℝ) - π / 2 * 2 ^ 136) + ((atanFixed 136 ((j : ℤ) * 2 ^ 130) : ℝ) - arctan ((j : ℝ) / 64) * 2 ^ 136)| := by
            congr 1; ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 1 + (0 + 5) := add_le_add h135 e
        _ = 6 := by norm_num
  · unfold angleVal; dsimp only
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- The base past atan(1/64) but at j = 0 of the first octant, where it is 0. -/
theorem angleVal_ge {oct j : ℕ} (ho : oct ≤ 3) (hj : j ≤ 64) (h : oct ≠ 0 ∨ j ≠ 0) : 0.0156 ≤ angleVal oct j := by
  have hτ₀ : (0 : ℝ) ≤ (j : ℝ) / 64 := by positivity
  have a₀ : 0 ≤ arctan ((j : ℝ) / 64) := arctan_nonneg.2 hτ₀
  have a₁ : arctan ((j : ℝ) / 64) ≤ π / 4 := by
    rw [← arctan_one]; exact arctan_le_arctan_iff.2 (by rw [div_le_one (by norm_num)]; exact_mod_cast hj)
  have π₀ := pi_gt_d4
  unfold angleVal; dsimp only
  split_ifs with h₀
  · subst h₀
    have hj' : 1 ≤ j := by omega
    -- atan(1/64) ≥ 1/64 − (1/64)³/3
    have s := atan_sub_atanSum 1 (x := (1 : ℝ) / 64) (by norm_num)
    have hs : atanSum 1 ((1 : ℝ) / 64) = 1 / 64 := by simp [atanSum]
    rw [hs] at s
    have m : arctan (1 / 64) ≤ arctan ((j : ℝ) / 64) :=
      arctan_le_arctan_iff.2 (by gcongr; exact_mod_cast hj')
    have := (abs_le.1 s).1
    norm_num at this
    linarith
  all_goals linarith

/-! ## The reduction -/

theorem η_dd {x : ℝ} (h : 1 / 2 ^ 260 ≤ x) : η ≤ 1 / 10 ^ 30 * (U * U) * x := by
  have h1 : (1 : ℝ) / 10 ^ 30 * (1 / 2 ^ 106) * (1 / 2 ^ 260) = 1 / (10 ^ 30 * 2 ^ 106 * 2 ^ 260) := by
    rw [div_mul_div_comm, div_mul_div_comm, one_mul, one_mul]
  have e : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 10 ^ 30 * (U * U) * (1 / 2 ^ 260) := by
    rw [UU_val, h1]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (10 : ℝ) ^ 30 * 2 ^ 106 * 2 ^ 260 ≤ 2 ^ 100 * 2 ^ 106 * 2 ^ 260 := by gcongr; norm_num
      _ = 2 ^ 466 := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ 1075 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc η ≤ 1 / 2 ^ 1075 := η_tiny
    _ ≤ 1 / 10 ^ 30 * (U * U) * (1 / 2 ^ 260) := e
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by have := U_pos; positivity)

theorem U_le {a : ℝ} (h : 0 ≤ a) : U * a ≤ 1 / 10 ^ 15 * a :=
  mul_le_mul_of_nonneg_right (by rw [U_val]; norm_num) h

/-- **The numerator** n − c·d: the high parts' difference exactly, three roundings of the low parts. -/
theorem atanNum_err (b : Build) {n d : DD ℝ} (hn : n.Ok) (hd : d.Ok) {c : ℝ} (hc : IsDouble c) (c₀ : 0 ≤ c) (c₁ : c ≤ 1)
    (n₀ : 0 ≤ n.hi) (nd : n.hi ≤ d.hi) (d₁ : 1 / 2 ^ 260 ≤ d.hi) (small : |n.val - c * d.val| ≤ 0.016 * d.hi) :
    (b.twoSum (b.twoSum n.hi (-(b.twoProd c d.hi).hi)).hi (b.rnd ((b.twoSum n.hi (-(b.twoProd c d.hi).hi)).lo
      + b.rnd (n.lo - b.rnd ((b.twoProd c d.hi).lo + b.prod 62 c d.lo))))).Ok
    ∧ |(b.twoSum (b.twoSum n.hi (-(b.twoProd c d.hi).hi)).hi (b.rnd ((b.twoSum n.hi (-(b.twoProd c d.hi).hi)).lo
      + b.rnd (n.lo - b.rnd ((b.twoProd c d.hi).lo + b.prod 62 c d.lo))))).val - (n.val - c * d.val)|
      ≤ 9.2 * (U * U) * d.hi := by
  have U₀ := U_pos; have hη := η_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  have d₀ : 0 < d.hi := lt_of_lt_of_le (by positivity) d₁
  have ηd := η_dd d₁
  have UU₀ : 0 ≤ U * U := by positivity
  have UU1 : U * U ≤ 1 := by nlinarith
  have ηd' : η ≤ 1 / 10 ^ 30 * d.hi := ηd.trans (by
    calc 1 / 10 ^ 30 * (U * U) * d.hi ≤ 1 / 10 ^ 30 * 1 * d.hi := by gcongr
      _ = _ := by ring)
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hc hd.hi
  set p := b.twoProd c d.hi
  have cd : |c * d.hi| ≤ d.hi := by rw [abs_mul, abs_of_nonneg c₀, abs_of_pos d₀]; nlinarith
  have dl : |d.lo| ≤ U * d.hi := by have := hd.small; rwa [abs_of_pos d₀] at this
  have nl : |n.lo| ≤ U * d.hi := by
    have := hn.small; rw [abs_of_nonneg n₀] at this
    exact this.trans (mul_le_mul_of_nonneg_left nd U₀.le)
  have cdl : |c * d.lo| ≤ U * d.hi := by
    rw [abs_mul, abs_of_nonneg c₀]
    calc c * |d.lo| ≤ 1 * |d.lo| := mul_le_mul_of_nonneg_right c₁ (abs_nonneg _)
      _ ≤ _ := by linarith
  obtain ⟨u₁, u₂, u₃⟩ := b.twoSum_spec hn.hi p₁.neg
  set u := b.twoSum n.hi (-p.hi)
  -- the low parts
  have q₁ := b.prod_err 62 c d.lo
  set P := b.prod 62 c d.lo
  have Up : U * |c * d.hi| ≤ U * d.hi := mul_le_mul_of_nonneg_left cd U₀.le
  have Ud : U * |c * d.lo| ≤ U * (U * d.hi) := mul_le_mul_of_nonneg_left cdl U₀.le
  have Ud₀ : 0 ≤ U * d.hi := by positivity
  have P₁ : |P| ≤ 1.0001 * U * d.hi + η := by
    have := abs_sub_abs_le_abs_sub P (c * d.lo)
    have := U_le Ud₀
    linarith
  have a₁ := b.rnd_err (p.lo + P)
  set A := b.rnd (p.lo + P)
  have pP : |p.lo + P| ≤ 2.0001 * U * d.hi + 3 * η := by
    have := abs_add_le p.lo P; linarith
  have Ua : U * |p.lo + P| ≤ U * (2.0001 * U * d.hi + 3 * η) := mul_le_mul_of_nonneg_left pP U₀.le
  have A₁ : |A| ≤ 2.0002 * U * d.hi + 4 * η := by
    have := abs_sub_abs_le_abs_sub A (p.lo + P)
    have := U_le Ud₀; have := U_le hη.le
    have : U * (2.0001 * U * d.hi + 3 * η) = 2.0001 * (U * (U * d.hi)) + 3 * (U * η) := by ring
    linarith
  have b₁ := b.rnd_err (n.lo - A)
  set B := b.rnd (n.lo - A)
  have nA : |n.lo - A| ≤ 3.0002 * U * d.hi + 4 * η := by
    have := abs_sub n.lo A; linarith
  have Ub : U * |n.lo - A| ≤ U * (3.0002 * U * d.hi + 4 * η) := mul_le_mul_of_nonneg_left nA U₀.le
  have B₁ : |B| ≤ 3.0004 * U * d.hi + 5 * η := by
    have := abs_sub_abs_le_abs_sub B (n.lo - A)
    have := U_le Ud₀; have := U_le hη.le
    have : U * (3.0002 * U * d.hi + 4 * η) = 3.0002 * (U * (U * d.hi)) + 4 * (U * η) := by ring
    linarith
  -- u, the high parts' difference
  have uv : u.hi + u.lo = n.hi - p.hi := u₂
  have nph : |n.hi - p.hi| ≤ 0.01601 * d.hi := by
    have e : n.hi - p.hi = (n.val - c * d.val) - n.lo + c * d.lo - (p.hi - c * d.hi) := by
      unfold DD.val; ring
    rw [e]
    have h₁ := abs_sub (n.val - c * d.val - n.lo + c * d.lo) (p.hi - c * d.hi)
    have h₂ := abs_add_le (n.val - c * d.val - n.lo) (c * d.lo)
    have h₃ := abs_sub (n.val - c * d.val) n.lo
    have : U * d.hi ≤ 1 / 10 ^ 15 * d.hi := mul_le_mul_of_nonneg_right U₁ d₀.le
    have : (U * U) * d.hi ≤ 1 / 10 ^ 15 * d.hi := by
      have : U * U ≤ 1 / 10 ^ 15 := by nlinarith
      exact mul_le_mul_of_nonneg_right this d₀.le
    linarith
  have ul : |u.lo| ≤ 0.01602 * U * d.hi := by
    have h₁ := u₁.small
    have h₂ := b.rnd_err (n.hi + -p.hi)
    rw [← u₃, ← sub_eq_add_neg] at h₂
    have h₃ : |u.hi| ≤ 0.016011 * d.hi := by
      have := abs_sub_abs_le_abs_sub u.hi (n.hi - p.hi)
      have : U * |n.hi - p.hi| ≤ 0.0000001 * d.hi := by
        have : U * |n.hi - p.hi| ≤ 1 / 10 ^ 15 * (0.01601 * d.hi) := mul_le_mul U₁ nph (abs_nonneg _) (by norm_num)
        linarith
      linarith
    calc |u.lo| ≤ U * |u.hi| := h₁
      _ ≤ U * (0.016011 * d.hi) := mul_le_mul_of_nonneg_left h₃ U₀.le
      _ ≤ _ := by linarith
  have c₁' := b.rnd_err (u.lo + B)
  set C := b.rnd (u.lo + B)
  have uB : |u.lo + B| ≤ 3.0165 * U * d.hi + 5 * η := by
    have := abs_add_le u.lo B; linarith
  have Uc : U * |u.lo + B| ≤ U * (3.0165 * U * d.hi + 5 * η) := mul_le_mul_of_nonneg_left uB U₀.le
  obtain ⟨v₁, v₂, -⟩ := b.twoSum_spec u₁.hi (b.rnd_double (u.lo + B))
  refine ⟨v₁, ?_⟩
  rw [v₂]
  have e : u.hi + C - (n.val - c * d.val) = (C - (u.lo + B)) + (B - (n.lo - A)) - (A - (p.lo + P)) - (P - c * d.lo)
      - (p.val - c * d.hi) := by
    have : u.hi = n.hi - p.hi - u.lo := by linarith
    rw [this]; unfold DD.val; ring
  rw [e]
  have k₁ := abs_sub ((C - (u.lo + B)) + (B - (n.lo - A)) - (A - (p.lo + P)) - (P - c * d.lo)) (p.val - c * d.hi)
  have k₂ := abs_sub ((C - (u.lo + B)) + (B - (n.lo - A)) - (A - (p.lo + P))) (P - c * d.lo)
  have k₃ := abs_sub ((C - (u.lo + B)) + (B - (n.lo - A))) (A - (p.lo + P))
  have k₄ := abs_add_le (C - (u.lo + B)) (B - (n.lo - A))
  have Uη := U_le hη.le
  have m₁ : U * (3.0165 * U * d.hi + 5 * η) = 3.0165 * (U * U * d.hi) + 5 * (U * η) := by ring
  have m₂ : U * (3.0002 * U * d.hi + 4 * η) = 3.0002 * (U * U * d.hi) + 4 * (U * η) := by ring
  have m₃ : U * (2.0001 * U * d.hi + 3 * η) = 2.0001 * (U * U * d.hi) + 3 * (U * η) := by ring
  have m₄ : U * (U * d.hi) = U * U * d.hi := by ring
  linarith

/-- **The denominator** d + c·n: the high parts' sum exactly, three roundings of the low parts. -/
theorem atanDen_err (b : Build) {n d : DD ℝ} (hn : n.Ok) (hd : d.Ok) {c : ℝ} (hc : IsDouble c) (c₀ : 0 ≤ c) (c₁ : c ≤ 1)
    (n₀ : 0 ≤ n.hi) (nd : n.hi ≤ d.hi) (d₁ : 1 / 2 ^ 260 ≤ d.hi) :
    (b.fastTwoSum (b.fastTwoSum d.hi (b.twoProd c n.hi).hi).hi (b.rnd ((b.fastTwoSum d.hi (b.twoProd c n.hi).hi).lo
      + b.rnd (b.rnd (d.lo + (b.twoProd c n.hi).lo) + b.prod 63 c n.lo)))).Ok
    ∧ |(b.fastTwoSum (b.fastTwoSum d.hi (b.twoProd c n.hi).hi).hi (b.rnd ((b.fastTwoSum d.hi (b.twoProd c n.hi).hi).lo
      + b.rnd (b.rnd (d.lo + (b.twoProd c n.hi).lo) + b.prod 63 c n.lo)))).val - (d.val + c * n.val)| ≤ 11.1 * (U * U) * d.hi
    ∧ 0.999 * d.hi ≤ (b.fastTwoSum (b.fastTwoSum d.hi (b.twoProd c n.hi).hi).hi (b.rnd ((b.fastTwoSum d.hi
      (b.twoProd c n.hi).hi).lo + b.rnd (b.rnd (d.lo + (b.twoProd c n.hi).lo) + b.prod 63 c n.lo)))).hi
    ∧ (b.fastTwoSum (b.fastTwoSum d.hi (b.twoProd c n.hi).hi).hi (b.rnd ((b.fastTwoSum d.hi (b.twoProd c n.hi).hi).lo
      + b.rnd (b.rnd (d.lo + (b.twoProd c n.hi).lo) + b.prod 63 c n.lo)))).hi ≤ 2.01 * d.hi := by
  have U₀ := U_pos; have hη := η_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  have d₀ : 0 < d.hi := lt_of_lt_of_le (by positivity) d₁
  have ηd := η_dd d₁
  have UU1 : U * U ≤ 1 := by nlinarith
  have ηd' : η ≤ 1 / 10 ^ 30 * d.hi := ηd.trans (by
    calc 1 / 10 ^ 30 * (U * U) * d.hi ≤ 1 / 10 ^ 30 * 1 * d.hi := by gcongr
      _ = _ := by ring)
  have Ud₀ : 0 ≤ U * d.hi := by positivity
  have dl : |d.lo| ≤ U * d.hi := by have := hd.small; rwa [abs_of_pos d₀] at this
  have nl : |n.lo| ≤ U * d.hi := by
    have := hn.small; rw [abs_of_nonneg n₀] at this
    exact this.trans (mul_le_mul_of_nonneg_left nd U₀.le)
  have cn₀ : 0 ≤ c * n.hi := mul_nonneg c₀ n₀
  have cn : c * n.hi ≤ d.hi := by nlinarith
  have cnl : |c * n.lo| ≤ U * d.hi := by
    rw [abs_mul, abs_of_nonneg c₀]
    calc c * |n.lo| ≤ 1 * |n.lo| := mul_le_mul_of_nonneg_right c₁ (abs_nonneg _)
      _ ≤ _ := by linarith
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := b.twoProd_spec hc hn.hi
  set r := b.twoProd c n.hi
  rw [abs_of_nonneg cn₀] at r₄ r₅
  have rh₀ : 0 ≤ r.hi := by change 0 ≤ b.rnd (c * n.hi); exact b.rnd_nonneg cn₀
  have rh₁ : r.hi ≤ d.hi := by
    change b.rnd (c * n.hi) ≤ d.hi
    calc b.rnd (c * n.hi) ≤ b.rnd d.hi := b.rnd_mono cn
      _ = d.hi := b.rnd_eq hd.hi
  have rl : |r.lo| ≤ U * d.hi + 2 * η := r₅.trans (by have := mul_le_mul_of_nonneg_left cn U₀.le; linarith)
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hd.hi r₁ (.inl (by rw [abs_of_nonneg rh₀, abs_of_pos d₀]; exact rh₁))
  set s := b.fastTwoSum d.hi r.hi
  have sh₁ : d.hi ≤ s.hi := by
    rw [s₃]; calc d.hi = b.rnd d.hi := (b.rnd_eq hd.hi).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  have sh₂ : s.hi ≤ 2 * d.hi := by
    rw [s₃]; calc b.rnd (d.hi + r.hi) ≤ b.rnd (2 * d.hi) := b.rnd_mono (by linarith)
      _ = 2 * d.hi := b.rnd_eq (by
        have := hd.hi.mul_zpow (k := 1) (by norm_num); rwa [zpow_one, mul_comm] at this)
  have sl : |s.lo| ≤ 2 * (U * d.hi) := by
    have := s₁.small; rw [abs_of_pos (show (0 : ℝ) < s.hi by linarith)] at this
    have := mul_le_mul_of_nonneg_left sh₂ U₀.le; linarith
  -- the low parts
  have a₁ := b.rnd_err (d.lo + r.lo)
  set A := b.rnd (d.lo + r.lo)
  have dr : |d.lo + r.lo| ≤ 2 * (U * d.hi) + 2 * η := by have := abs_add_le d.lo r.lo; linarith
  have Ua : U * |d.lo + r.lo| ≤ U * (2 * (U * d.hi) + 2 * η) := mul_le_mul_of_nonneg_left dr U₀.le
  have q₁ := b.prod_err 63 c n.lo
  set Q := b.prod 63 c n.lo
  have Uq : U * |c * n.lo| ≤ U * (U * d.hi) := mul_le_mul_of_nonneg_left cnl U₀.le
  have uu := U_le Ud₀; have uη := U_le hη.le
  have e₁ : U * (2 * (U * d.hi) + 2 * η) = 2 * (U * (U * d.hi)) + 2 * (U * η) := by ring
  have A₁ : |A| ≤ 2.0001 * (U * d.hi) + 3 * η := by
    have := abs_sub_abs_le_abs_sub A (d.lo + r.lo); linarith
  have Q₁ : |Q| ≤ 1.0001 * (U * d.hi) + η := by
    have := abs_sub_abs_le_abs_sub Q (c * n.lo); linarith
  have b₁ := b.rnd_err (A + Q)
  set B := b.rnd (A + Q)
  have AQ : |A + Q| ≤ 3.0002 * (U * d.hi) + 4 * η := by have := abs_add_le A Q; linarith
  have Ub : U * |A + Q| ≤ U * (3.0002 * (U * d.hi) + 4 * η) := mul_le_mul_of_nonneg_left AQ U₀.le
  have e₂ : U * (3.0002 * (U * d.hi) + 4 * η) = 3.0002 * (U * (U * d.hi)) + 4 * (U * η) := by ring
  have B₁ : |B| ≤ 3.0003 * (U * d.hi) + 5 * η := by
    have := abs_sub_abs_le_abs_sub B (A + Q); linarith
  have c₂ := b.rnd_err (s.lo + B)
  set C := b.rnd (s.lo + B)
  have sB : |s.lo + B| ≤ 5.0003 * (U * d.hi) + 5 * η := by have := abs_add_le s.lo B; linarith
  have Uc : U * |s.lo + B| ≤ U * (5.0003 * (U * d.hi) + 5 * η) := mul_le_mul_of_nonneg_left sB U₀.le
  have e₃ : U * (5.0003 * (U * d.hi) + 5 * η) = 5.0003 * (U * (U * d.hi)) + 5 * (U * η) := by ring
  have C₁ : |C| ≤ 5.0004 * (U * d.hi) + 6 * η := by
    have := abs_sub_abs_le_abs_sub C (s.lo + B); linarith
  have Cs : |C| ≤ |s.hi| := by
    rw [abs_of_pos (show (0 : ℝ) < s.hi by linarith)]
    have : U * d.hi ≤ 1 / 10 ^ 15 * d.hi := U_le d₀.le
    linarith
  obtain ⟨f₁, f₂, f₃⟩ := b.fastTwoSum_spec s₁.hi (b.rnd_double (s.lo + B)) (.inl Cs)
  refine ⟨f₁, ?_, ?_, ?_⟩
  · rw [f₂]
    have e : s.hi + C - (d.val + c * n.val) = (C - (s.lo + B)) + (B - (A + Q)) + (A - (d.lo + r.lo)) + (Q - c * n.lo)
        + (r.val - c * n.hi) := by
      have : s.hi + s.lo = d.hi + r.hi := s₂
      unfold DD.val at *; linarith
    rw [e]
    have k₁ := abs_add_le ((C - (s.lo + B)) + (B - (A + Q)) + (A - (d.lo + r.lo)) + (Q - c * n.lo)) (r.val - c * n.hi)
    have k₂ := abs_add_le ((C - (s.lo + B)) + (B - (A + Q)) + (A - (d.lo + r.lo))) (Q - c * n.lo)
    have k₃ := abs_add_le ((C - (s.lo + B)) + (B - (A + Q))) (A - (d.lo + r.lo))
    have k₄ := abs_add_le (C - (s.lo + B)) (B - (A + Q))
    have m : U * (U * d.hi) = U * U * d.hi := by ring
    linarith
  · rw [f₃]
    have h := abs_le.1 (b.rnd_err (s.hi + C))
    have x₀ : 0 ≤ s.hi + C := by
      have : U * d.hi ≤ 1 / 10 ^ 15 * d.hi := U_le d₀.le
      linarith [(abs_le.1 C₁).1]
    rw [abs_of_nonneg x₀] at h
    have := U_le x₀
    have : U * d.hi ≤ 1 / 10 ^ 15 * d.hi := U_le d₀.le
    linarith [(abs_le.1 C₁).1, (abs_le.1 C₁).2]
  · rw [f₃]
    have h := abs_le.1 (b.rnd_err (s.hi + C))
    have x₀ : 0 ≤ s.hi + C := by
      have : U * d.hi ≤ 1 / 10 ^ 15 * d.hi := U_le d₀.le
      linarith [(abs_le.1 C₁).1]
    rw [abs_of_nonneg x₀] at h
    have := U_le x₀
    have : U * d.hi ≤ 1 / 10 ^ 15 * d.hi := U_le d₀.le
    linarith [(abs_le.1 C₁).1, (abs_le.1 C₁).2]

theorem rnd_abs_le (b : Build) (x : ℝ) : |b.rnd x| ≤ (1 + U) * |x| + η := by
  have := b.rnd_err x; have := abs_sub_abs_le_abs_sub (b.rnd x) x; linarith

theorem tiny670 : (1 : ℝ) / 2 ^ 670 ≤ 1 / 10 ^ 200 := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (10 : ℝ) ^ 200 ≤ 10 ^ 201 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ = (10 ^ 3) ^ 67 := by rw [← pow_mul]
    _ ≤ (2 ^ 10) ^ 67 := pow_le_pow_left₀ (by norm_num) (by norm_num) 67
    _ = 2 ^ 670 := by rw [← pow_mul]

/-- `div` of a numerator below the divisor, by a divisor from 2^-260 to 2^400: its parts at most 20 times the quotient
of the high parts, and a little. -/
theorem ddDiv_mag (b : Build) {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (y₀ : 1 / 2 ^ 260 ≤ |y.hi|) (y₁ : |y.hi| ≤ 2 ^ 400)
    (xy : |x.hi| ≤ |y.hi|) :
    |(b.ddDiv x y).hi| ≤ 20 * (|x.hi| / |y.hi|) + 1 / 10 ^ 190 ∧ |(b.ddDiv x y).lo| ≤ 20 * (|x.hi| / |y.hi|) + 1 / 10 ^ 190 := by
  have U₀ := U_pos; have hη := η_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  set Y := |y.hi| with hY
  have Y₀ : 0 < Y := lt_of_lt_of_le (by positivity) y₀
  set a := |x.hi| / Y with ha
  have a₀ : 0 ≤ a := by positivity
  have a₁ : a ≤ 1 := by rw [ha, div_le_one Y₀]; exact xy
  have xa : |x.hi| = a * Y := by rw [ha]; field_simp
  -- what the least doubles add, against the scales
  have η₁ : η * Y ≤ 1 / 10 ^ 200 := by
    calc η * Y ≤ 1 / 2 ^ 1075 * 2 ^ 400 := mul_le_mul η_tiny y₁ Y₀.le (by positivity)
      _ = 1 / 2 ^ 675 := by rw [show (1075 : ℕ) = 675 + 400 by norm_num, pow_add]; field_simp
      _ ≤ 1 / 2 ^ 670 := pow_le_pow' (by norm_num)
      _ ≤ _ := tiny670
  have iy : 1 / Y ≤ 2 ^ 260 := by
    rw [div_le_iff₀ Y₀]; calc (1 : ℝ) = 2 ^ 260 * (1 / 2 ^ 260) := by field_simp
      _ ≤ _ := by gcongr
  have η₂ : η * (1 / Y) ≤ 1 / 10 ^ 200 := by
    calc η * (1 / Y) ≤ 1 / 2 ^ 1075 * 2 ^ 260 := mul_le_mul η_tiny iy (by positivity) (by positivity)
      _ = 1 / 2 ^ 815 := by rw [show (1075 : ℕ) = 815 + 260 by norm_num, pow_add]; field_simp
      _ ≤ 1 / 2 ^ 670 := pow_le_pow' (by norm_num)
      _ ≤ _ := tiny670
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  set E := η * Y with hE
  set F := η * (1 / Y) with hF
  have E₀ : 0 ≤ E := by positivity
  have F₀ : 0 ≤ F := by positivity
  have yl : |y.lo| ≤ U * Y := hy.small
  have xl : |x.lo| ≤ U * (a * Y) := by rw [← xa]; exact hx.small
  have aY₀ : 0 ≤ a * Y := by positivity
  unfold Machine.ddDiv
  dsimp only
  -- 1/y.hi and q
  have i₁ := rnd_abs_le b (1 / y.hi)
  set I := b.rnd (1 / y.hi)
  rw [abs_div, abs_one, ← hY] at i₁
  have uY := U_le (le_of_lt (one_div_pos.2 Y₀))
  have iY₀ : 0 < 1 / Y := one_div_pos.2 Y₀
  have i₂ : |I| ≤ 1.0001 * (1 / Y) + η := by linarith
  have q₁ := rnd_abs_le b (x.hi * I)
  set q := b.rnd (x.hi * I)
  have xI : |x.hi * I| ≤ 1.0002 * a := by
    rw [abs_mul, xa]
    calc a * Y * |I| ≤ a * Y * (1.0001 * (1 / Y) + η) := mul_le_mul_of_nonneg_left i₂ aY₀
      _ = 1.0001 * a + a * E := by rw [hE]; field_simp
      _ ≤ 1.0001 * a + a * (1 / 10 ^ 200) := by gcongr
      _ ≤ _ := by nlinarith
  have q₂ : |q| ≤ 1.0003 * a + η := by
    have := U_le (abs_nonneg (x.hi * I)); nlinarith
  -- the product q·y.hi and the residual, in units of Y
  obtain ⟨-, -, -, p₄, p₅⟩ := b.twoProd_spec (b.rnd_double (x.hi * I)) hy.hi
  set p := b.twoProd q y.hi
  have qy : |q * y.hi| ≤ 1.0003 * (a * Y) + E := by
    rw [abs_mul, ← hY, hE]
    calc |q| * Y ≤ (1.0003 * a + η) * Y := mul_le_mul_of_nonneg_right q₂ Y₀.le
      _ = _ := by ring
  have ph : |p.hi| ≤ 1.0004 * (a * Y) + 2 * E + η := by
    have := abs_sub_abs_le_abs_sub p.hi (q * y.hi)
    have := U_le (abs_nonneg (q * y.hi))
    linarith
  have pl : |p.lo| ≤ 0.0001 * (a * Y) + E + 2 * η := by
    have := U_le (abs_nonneg (q * y.hi)); linarith
  have s₁ := rnd_abs_le b (x.hi - p.hi)
  have xp : |x.hi - p.hi| ≤ 2.0004 * (a * Y) + 2 * E + η := by
    have := abs_sub x.hi p.hi; linarith
  have s₁' : |b.rnd (x.hi - p.hi)| ≤ 2.0005 * (a * Y) + 3 * E + 3 * η := by
    have := U_le (abs_nonneg (x.hi - p.hi)); have := U_le E₀; have := U_le hη.le; have := U_le aY₀
    have h : U * (2.0004 * (a * Y) + 2 * E + η) = 2.0004 * (U * (a * Y)) + 2 * (U * E) + U * η := by ring
    have h' : U * |x.hi - p.hi| ≤ U * (2.0004 * (a * Y) + 2 * E + η) := mul_le_mul_of_nonneg_left xp U₀.le
    linarith
  set A := b.rnd (x.hi - p.hi)
  have s₂ := rnd_abs_le b (A - p.lo)
  have s₂' : |b.rnd (A - p.lo)| ≤ 2.0007 * (a * Y) + 5 * E + 7 * η := by
    have h₀ := abs_sub A p.lo
    have h₁ : |A - p.lo| ≤ 2.0006 * (a * Y) + 4 * E + 5 * η := by linarith
    have h' : U * |A - p.lo| ≤ U * (2.0006 * (a * Y) + 4 * E + 5 * η) := mul_le_mul_of_nonneg_left h₁ U₀.le
    have := U_le E₀; have := U_le hη.le; have := U_le aY₀
    have h : U * (2.0006 * (a * Y) + 4 * E + 5 * η) = 2.0006 * (U * (a * Y)) + 4 * (U * E) + 5 * (U * η) := by ring
    linarith
  set B := b.rnd (A - p.lo)
  have pr' : |b.prod 24 q y.lo| ≤ 0.0001 * (a * Y) + E + 2 * η := by
    have h : |b.prod 24 q y.lo| ≤ (1 + U) * |q * y.lo| + η := by
      unfold Machine.prod; split_ifs
      · have := mul_nonneg U₀.le (abs_nonneg (q * y.lo)); have := abs_nonneg (q * y.lo); linarith
      · exact rnd_abs_le b _
    have h₂ : |q * y.lo| ≤ (1.0003 * a + η) * (U * Y) := by
      rw [abs_mul]; exact mul_le_mul q₂ yl (abs_nonneg _) (by positivity)
    have h₃ : (1.0003 * a + η) * (U * Y) = 1.0003 * (U * (a * Y)) + U * E := by rw [hE]; ring
    have := U_le aY₀; have := U_le E₀; have := U_le (abs_nonneg (q * y.lo))
    linarith
  set P := b.prod 24 q y.lo
  have s₃ := rnd_abs_le b (x.lo - P)
  have s₃' : |b.rnd (x.lo - P)| ≤ 0.0003 * (a * Y) + 2 * E + 4 * η := by
    have h₀ := abs_sub x.lo P
    have := U_le aY₀
    have h₁ : |x.lo - P| ≤ 0.0002 * (a * Y) + E + 2 * η := by linarith
    have h' : U * |x.lo - P| ≤ U * (0.0002 * (a * Y) + E + 2 * η) := mul_le_mul_of_nonneg_left h₁ U₀.le
    have := U_le E₀; have := U_le hη.le
    have h : U * (0.0002 * (a * Y) + E + 2 * η) = 0.0002 * (U * (a * Y)) + U * E + 2 * (U * η) := by ring
    linarith
  set C := b.rnd (x.lo - P)
  have s₄ := rnd_abs_le b (B + C)
  have r₁ : |b.rnd (B + C)| ≤ 2.0011 * (a * Y) + 8 * E + 13 * η := by
    have h₀ := abs_add_le B C
    have h₁ : |B + C| ≤ 2.001 * (a * Y) + 7 * E + 11 * η := by linarith
    have h' : U * |B + C| ≤ U * (2.001 * (a * Y) + 7 * E + 11 * η) := mul_le_mul_of_nonneg_left h₁ U₀.le
    have := U_le E₀; have := U_le hη.le; have := U_le aY₀
    have h : U * (2.001 * (a * Y) + 7 * E + 11 * η) = 2.001 * (U * (a * Y)) + 7 * (U * E) + 11 * (U * η) := by ring
    linarith
  set r := b.rnd (B + C)
  -- the correction r/y.hi
  have rI : |r * I| ≤ 2.0014 * a + 1 / 10 ^ 198 := by
    rw [abs_mul]
    have e : (2.0011 * (a * Y) + 8 * E + 13 * η) * (1.0001 * (1 / Y) + η)
        = 2.0011 * 1.0001 * a + 8 * 1.0001 * η + 13 * 1.0001 * F + 2.0011 * (a * E) + 8 * (η * E) + 13 * (η * η) := by
      rw [hE, hF]; field_simp; ring
    have m₁ : a * E ≤ 1 * (1 / 10 ^ 200) := mul_le_mul a₁ η₁ E₀ (by norm_num)
    have m₂ : η * E ≤ 1 * (1 / 10 ^ 200) := mul_le_mul (by linarith) η₁ E₀ (by norm_num)
    have m₃ : η * η ≤ 1 * (1 / 10 ^ 200) := mul_le_mul (by linarith) ηs hη.le (by norm_num)
    calc |r| * |I| ≤ (2.0011 * (a * Y) + 8 * E + 13 * η) * (1.0001 * (1 / Y) + η) :=
          mul_le_mul r₁ i₂ (abs_nonneg _) (by positivity)
      _ = _ := e
      _ ≤ _ := by linarith
  have c₁ := rnd_abs_le b (r * I)
  have c₂ : |b.rnd (r * I)| ≤ 2.0015 * a + 1 / 10 ^ 197 := by
    have h₀ := U_le (abs_nonneg (r * I))
    have h₁ : 1 / 10 ^ 15 * |r * I| ≤ 1 / 10 ^ 15 * (2.0014 * a + 1 / 10 ^ 198) := by gcongr
    linarith
  set K := b.rnd (r * I)
  have h₁ := rnd_abs_le b (q + K)
  have h₂ : |b.rnd (q + K)| ≤ 3.002 * a + 1 / 10 ^ 196 := by
    have h₀ := abs_add_le q K
    have h₃ : |q + K| ≤ 3.0018 * a + 2 / 10 ^ 197 := by linarith
    have h₄ := U_le (abs_nonneg (q + K))
    have h₅ : 1 / 10 ^ 15 * |q + K| ≤ 1 / 10 ^ 15 * (3.0018 * a + 2 / 10 ^ 197) := by gcongr
    linarith
  have l₁ := rnd_abs_le b (b.rnd (q + K) - q)
  have l₂ : |b.rnd (b.rnd (q + K) - q)| ≤ 4.01 * a + 1 / 10 ^ 195 := by
    have h₀ := abs_sub (b.rnd (q + K)) q
    have h₃ : |b.rnd (q + K) - q| ≤ 4.0023 * a + 2 / 10 ^ 196 := by linarith
    have h₄ := U_le (abs_nonneg (b.rnd (q + K) - q))
    have h₅ : 1 / 10 ^ 15 * |b.rnd (q + K) - q| ≤ 1 / 10 ^ 15 * (4.0023 * a + 2 / 10 ^ 196) := by gcongr
    linarith
  have l₃ := rnd_abs_le b (K - b.rnd (b.rnd (q + K) - q))
  have l₄ : |b.rnd (K - b.rnd (b.rnd (q + K) - q))| ≤ 6.1 * a + 1 / 10 ^ 194 := by
    have h₀ := abs_sub K (b.rnd (b.rnd (q + K) - q))
    have h₃ : |K - b.rnd (b.rnd (q + K) - q)| ≤ 6.0115 * a + 2 / 10 ^ 195 := by linarith
    have h₄ := U_le (abs_nonneg (K - b.rnd (b.rnd (q + K) - q)))
    have h₅ : 1 / 10 ^ 15 * |K - b.rnd (b.rnd (q + K) - q)| ≤ 1 / 10 ^ 15 * (6.0115 * a + 2 / 10 ^ 195) := by gcongr
    linarith
  unfold Machine.fastTwoSum
  dsimp only
  constructor <;> linarith

/-- At c = 0 the numerator is n itself. -/
theorem atanNum_zero (b : Build) {n d : DD ℝ} (hn : n.Ok) :
    b.twoSum (b.twoSum n.hi (-(b.twoProd 0 d.hi).hi)).hi (b.rnd ((b.twoSum n.hi (-(b.twoProd 0 d.hi).hi)).lo
      + b.rnd (n.lo - b.rnd ((b.twoProd 0 d.hi).lo + b.prod 62 0 d.lo)))) = b.twoSum n.hi n.lo := by
  have z := b.rnd_zero
  have p : b.twoProd 0 d.hi = ⟨0, 0⟩ := by simp [Machine.twoProd, z]
  have q : b.prod 62 0 d.lo = 0 := by unfold Machine.prod; split_ifs <;> simp [z]
  have u : b.twoSum n.hi (-0) = ⟨n.hi, 0⟩ := by
    simp [Machine.twoSum, b.rnd_eq hn.hi, z]
  rw [p]; dsimp only; rw [u, q]; dsimp only
  rw [add_zero, z, sub_zero, b.rnd_eq hn.lo, zero_add, b.rnd_eq hn.lo]

theorem zpow_le_div {k m : ℕ} (h : m ≤ k) : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 2 ^ m := by
  rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem half_pow (k : ℕ) : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 * (1 / 2 ^ k) := by rw [pow_succ]; field_simp

theorem atanNum_zero' (b : Build) {n d : DD ℝ} (hn : n.Ok) {c : ℝ} (hc : c = 0) :
    b.twoSum (b.twoSum n.hi (-(b.twoProd c d.hi).hi)).hi (b.rnd ((b.twoSum n.hi (-(b.twoProd c d.hi).hi)).lo
      + b.rnd (n.lo - b.rnd ((b.twoProd c d.hi).lo + b.prod 62 c d.lo)))) = b.twoSum n.hi n.lo := by
  subst hc; exact atanNum_zero b hn

/-- n's own sum: 0, or past 2^-400. -/
theorem twoSum_self_big (b : Build) {n : DD ℝ} (hn : n.Ok) (n₀ : 0 ≤ n.hi) (nz : n.hi = 0 ∨ 1 / 2 ^ 260 ≤ n.hi) :
    (b.twoSum n.hi n.lo).hi = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |(b.twoSum n.hi n.lo).hi| := by
  obtain ⟨-, -, hh⟩ := b.twoSum_spec hn.hi hn.lo
  rw [hh]
  rcases nz with h | h
  · have l : n.lo = 0 := by have := hn.small; rw [h, abs_zero, mul_zero] at this; exact abs_nonpos_iff.1 this
    left; rw [h, l, add_zero, b.rnd_zero]
  · right
    have nl := hn.small; rw [abs_of_nonneg n₀] at nl
    have U₁ := U_le n₀
    have p₀ : 0 ≤ n.hi + n.lo := by linarith [neg_abs_le n.lo]
    have r := b.rnd_err (n.hi + n.lo)
    rw [abs_of_nonneg p₀] at r
    have ηs : η ≤ 1 / 10 ^ 30 * (U * U) * n.hi := η_dd (le_trans (pow_le_pow' (by norm_num)) h)
    have UU : U * U ≤ 1 := by have := U_pos; have : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
                              nlinarith
    have ηs' : η ≤ 1 / 10 ^ 30 * n.hi := ηs.trans (by
      calc 1 / 10 ^ 30 * (U * U) * n.hi ≤ 1 / 10 ^ 30 * 1 * n.hi := by gcongr
        _ = _ := by ring)
    have U₂ := U_le p₀
    have big : 1 / 2 ^ 261 ≤ |b.rnd (n.hi + n.lo)| := by
      have e : (1 : ℝ) / 2 ^ 261 = 1 / 2 * (1 / 2 ^ 260) := half_pow 260
      have := le_abs_self (b.rnd (n.hi + n.lo))
      have nn := neg_abs_le n.lo
      have rr := (abs_le.1 r).1
      generalize (1 : ℝ) / 2 ^ 261 = v at *
      generalize (1 : ℝ) / 2 ^ 260 = w at *
      linarith
    exact (zpow_le_div (by norm_num : 261 ≤ 400)).trans big

/-- **The quotient** of `atan_reduce`, from its numerator and denominator near Nt and Dt: within 12·U² of Nt/Dt, and a
double-double, or below 2^-135 where `P` holds. -/
theorem atanDiv_err (b : Build) {num den : DD ℝ} (numOk : num.Ok) (denOk : den.Ok) {Nt Dt D h : ℝ} {P : Prop}
    (h₁ : 1 / 2 ^ 258 ≤ h) (h₂ : h ≤ 2 ^ 390) (hD : 0.9999 * h ≤ D) (hDt : D ≤ Dt) (hNt : |Nt| ≤ 0.0156251 * Dt)
    (hNt' : |Nt| ≤ 0.016 * h) (numE : |num.val - Nt| ≤ 9.2 * (U * U) * h) (denE : |den.val - Dt| ≤ 11.1 * (U * U) * h)
    (denLo : 0.999 * h ≤ den.hi) (denHi : den.hi ≤ 2.01 * h)
    (zero : num.hi = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |num.hi| ∨ P) :
    |(b.ddDiv num den).val - Nt / Dt| ≤ 12 * (U * U) ∧ ((b.ddDiv num den).Ok ∨ (IsDouble (b.ddDiv num den).hi
      ∧ IsDouble (b.ddDiv num den).lo ∧ |(b.ddDiv num den).hi| ≤ 1 / 2 ^ 135 ∧ |(b.ddDiv num den).lo| ≤ 1 / 2 ^ 135 ∧ P)) := by
  have U₀ := U_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  have h₀ : 0 < h := lt_of_lt_of_le (by positivity) h₁
  have UU : U * U ≤ 1 / 10 ^ 30 := by nlinarith
  have UUh : U * U * h ≤ 1 / 10 ^ 30 * h := mul_le_mul_of_nonneg_right UU h₀.le
  have Dt₀ : 0 < Dt := by linarith
  have denV : 0.998 * h ≤ den.val := by linarith [(abs_le.1 denE).1]
  have den₀ : 0 < den.val := by linarith
  have quot : |num.val / den.val - Nt / Dt| ≤ 9.6 * (U * U) := by
    have split : num.val / den.val - Nt / Dt = (num.val - Nt) / den.val + Nt * (Dt - den.val) / (den.val * Dt) := by
      field_simp; ring
    rw [split]
    have k₁ : |(num.val - Nt) / den.val| ≤ 9.22 * (U * U) := by
      rw [abs_div, abs_of_pos den₀, div_le_iff₀ den₀]
      have : 9.22 * (U * U) * (0.998 * h) ≤ 9.22 * (U * U) * den.val := mul_le_mul_of_nonneg_left denV (by positivity)
      have : 0 ≤ U * U * h := by positivity
      linarith
    have k₂ : |Nt * (Dt - den.val) / (den.val * Dt)| ≤ 0.2 * (U * U) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < den.val * Dt), div_le_iff₀ (by positivity),
        abs_sub_comm Dt den.val]
      have k₃ : |den.val - Dt| ≤ 11.1 * (U * U) * (1.003 * den.val) :=
        denE.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      calc |Nt| * |den.val - Dt| ≤ (0.0156251 * Dt) * (11.1 * (U * U) * (1.003 * den.val)) :=
            mul_le_mul hNt k₃ (abs_nonneg _) (by positivity)
        _ = 0.0156251 * 11.1 * 1.003 * (U * U) * (den.val * Dt) := by ring
        _ ≤ 0.2 * (U * U) * (den.val * Dt) := by
          have : 0 ≤ U * U * (den.val * Dt) := by positivity
          nlinarith
    exact (abs_add_le _ _).trans (by linarith [mul_self_nonneg U])
  have numV : |num.val| ≤ 0.0161 * h := by
    have := abs_sub_abs_le_abs_sub num.val Nt
    have : 9.2 * (U * U) * h ≤ 9.2 * (1 / 10 ^ 30 * h) := by rw [mul_assoc]; gcongr
    linarith
  have numH := numOk.hi_le
  have den₁ : 1 / 2 ^ 259 ≤ den.hi := by
    have e : (1 : ℝ) / 2 ^ 259 = 1 / 2 * (1 / 2 ^ 258) := half_pow 258
    have m := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 0.999 by norm_num)
    have dl := denLo
    generalize (1 : ℝ) / 2 ^ 259 = v at *
    generalize (1 : ℝ) / 2 ^ 258 = w at *
    linarith
  have denP : 0 < den.hi := lt_of_lt_of_le (by positivity) den₁
  have y₀ : (2 : ℝ) ^ (-400 : ℤ) ≤ |den.hi| := by
    rw [abs_of_pos denP]; exact (zpow_le_div (by norm_num)).trans den₁
  have y₁ : |den.hi| ≤ (2 : ℝ) ^ (400 : ℤ) := by
    rw [abs_of_pos denP, show (400 : ℤ) = ((390 + 10 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add]
    calc den.hi ≤ 2.01 * h := denHi
      _ ≤ 2.01 * 2 ^ 390 := by gcongr
      _ ≤ _ := by rw [mul_comm]; gcongr; norm_num
  by_cases hbig : num.hi = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |num.hi|
  · obtain ⟨tOk, tE⟩ := b.ddDiv_err numOk denOk hbig y₀ y₁
    refine ⟨?_, .inl tOk⟩
    have k₁ : |(b.ddDiv num den).val - num.val / den.val| ≤ 0.35 * (U * U) := by
      have e : (b.ddDiv num den).val - num.val / den.val = ((b.ddDiv num den).val * den.val - num.val) / den.val := by
        field_simp
      rw [e, abs_div, abs_of_pos den₀, div_le_iff₀ den₀]
      have k : |num.hi| ≤ 0.01611 * h := by
        have : 2 * U * |num.val| ≤ 2 * (1 / 10 ^ 15) * (0.0161 * h) := by gcongr
        linarith
      calc _ ≤ 21.5 * (U * U) * |num.hi| := tE
        _ ≤ 21.5 * (U * U) * (0.01611 * h) := by gcongr
        _ ≤ 0.35 * (U * U) * (0.998 * h) := by
          have : 0 ≤ U * U * h := by positivity
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left denV (by positivity)
    calc _ = |((b.ddDiv num den).val - num.val / den.val) + (num.val / den.val - Nt / Dt)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 0.35 * (U * U) + 9.6 * (U * U) := add_le_add k₁ quot
      _ ≤ _ := by linarith [mul_self_nonneg U]
  · have hP : P := by
      rcases zero with hz | hz | hP
      exacts [absurd (.inl hz) hbig, absurd (.inr hz) hbig, hP]
    push Not at hbig
    obtain ⟨-, nsmall⟩ := hbig
    have xy : |num.hi| ≤ |den.hi| := by linarith
    have y₀' : 1 / 2 ^ 260 ≤ |den.hi| := by
      rw [abs_of_pos denP]; exact le_trans (pow_le_pow' (by norm_num)) den₁
    have y₁' : |den.hi| ≤ 2 ^ 400 := by rw [← zpow_natCast]; exact_mod_cast y₁
    obtain ⟨m₁, m₂⟩ := ddDiv_mag b numOk denOk y₀' y₁' xy
    have ratio : |num.hi| / |den.hi| ≤ 1 / 2 ^ 141 := by
      rw [div_le_iff₀ (abs_pos.2 denP.ne'), abs_of_pos denP]
      have e : (1 : ℝ) / 2 ^ 141 * (1 / 2 ^ 259) = 1 / 2 ^ 400 := by rw [div_mul_div_comm, one_mul, ← pow_add]
      have e' : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 := by rw [zpow_neg, one_div]; rfl
      have m := mul_le_mul_of_nonneg_left den₁ (show (0 : ℝ) ≤ 1 / 2 ^ 141 by positivity)
      have ns := nsmall
      rw [e'] at ns
      generalize (1 : ℝ) / 2 ^ 400 = v at *
      generalize (1 : ℝ) / 2 ^ 259 = w at *
      linarith
    have tiny : 20 * (|num.hi| / |den.hi|) + 1 / 10 ^ 190 ≤ 1 / 2 ^ 135 := by
      have a : (1 : ℝ) / 10 ^ 190 ≤ 1 / 2 ^ 140 := one_div_le_one_div_of_le (by positivity)
        ((show (2 : ℝ) ^ 140 ≤ 10 ^ 190 by norm_num))
      have e : (1 : ℝ) / 2 ^ 135 = 64 * (1 / 2 ^ 141) := by norm_num
      have e' : (1 : ℝ) / 2 ^ 140 = 2 * (1 / 2 ^ 141) := by norm_num
      have : (0 : ℝ) ≤ 1 / 2 ^ 141 := by positivity
      linarith
    have dbl : IsDouble (b.ddDiv num den).hi ∧ IsDouble (b.ddDiv num den).lo := by
      unfold Machine.ddDiv Machine.fastTwoSum; exact ⟨b.rnd_double _, b.rnd_double _⟩
    refine ⟨?_, .inr ⟨dbl.1, dbl.2, m₁.trans tiny, m₂.trans tiny, hP⟩⟩
    have tv : |(b.ddDiv num den).val| ≤ 2 * (1 / 2 ^ 135) := by
      unfold DD.val; have := abs_add_le (b.ddDiv num den).hi (b.ddDiv num den).lo; linarith [m₁.trans tiny, m₂.trans tiny]
    have tsb : |Nt / Dt| ≤ 9.3 * (U * U) := by
      rw [abs_div, abs_of_pos Dt₀, div_le_iff₀ Dt₀]
      have k₁ : |num.val| ≤ 0.001 * (U * U) * h := by
        have e' : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 := by rw [zpow_neg, one_div]; rfl
        have v := numOk.val_le
        have : (1 + U) * |num.hi| ≤ 2 * |num.hi| := by gcongr; linarith
        have w : 2 * (1 / 2 ^ 400 : ℝ) ≤ 0.001 * (U * U) * (1 / 2 ^ 258) := by
          rw [UU_val, show (400 : ℕ) = 106 + 258 + 36 by norm_num, pow_add, pow_add]
          field_simp; norm_num
        have w' := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 0.001 * (U * U) by positivity)
        have ns := nsmall
        rw [e'] at ns
        generalize (1 : ℝ) / 2 ^ 400 = v at *
        generalize (1 : ℝ) / 2 ^ 258 = w at *
        linarith
      have k₂ := abs_sub_abs_le_abs_sub Nt num.val
      rw [abs_sub_comm] at k₂
      have k₃ : 9.3 * (U * U) * (0.9999 * h) ≤ 9.3 * (U * U) * Dt :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : 0 ≤ U * U * h := by positivity
      linarith
    have w : 2 * (1 / 2 ^ 135 : ℝ) ≤ 0.1 * (U * U) := by
      rw [UU_val, show (135 : ℕ) = 106 + 29 by norm_num, pow_add]; field_simp; norm_num
    calc _ ≤ |(b.ddDiv num den).val| + |Nt / Dt| := abs_sub _ _
      _ ≤ _ := by linarith

/-- **`atan_reduce`'s t**, for 0 ≤ n ≤ d with d from 2^-258 to 2^390, n 0 or past 2^-260, and c = j/64 within 1/128 and
a hair of n/d: within 12·U² of (n − c·d)/(d + c·n), and a double-double, or below 2^-135 with j ≥ 1. -/
theorem atanT_err (b : Build) {n d : DD ℝ} (hn : n.Ok) (hd : d.Ok) {j : ℤ} (j₀ : 0 ≤ j) (j₁ : j ≤ 64) (n₀ : 0 ≤ n.hi)
    (nd : n.hi ≤ d.hi) (d₁ : 1 / 2 ^ 258 ≤ d.hi) (d₂ : d.hi ≤ 2 ^ 390) (nz : n.hi = 0 ∨ 1 / 2 ^ 260 ≤ n.hi)
    (small : |n.val - (j : ℝ) / 64 * d.val| ≤ 0.0078126 * d.val) :
    |(n.val - (j : ℝ) / 64 * d.val) / (d.val + (j : ℝ) / 64 * n.val)| ≤ 0.0078126
      ∧ |(b.ddAtanT n d j).val - (n.val - (j : ℝ) / 64 * d.val) / (d.val + (j : ℝ) / 64 * n.val)| ≤ 12 * (U * U)
      ∧ ((b.ddAtanT n d j).Ok ∨ (IsDouble (b.ddAtanT n d j).hi ∧ IsDouble (b.ddAtanT n d j).lo
        ∧ |(b.ddAtanT n d j).hi| ≤ 1 / 2 ^ 135 ∧ |(b.ddAtanT n d j).lo| ≤ 1 / 2 ^ 135 ∧ 1 ≤ j)) := by
  have U₀ := U_pos
  have d₀ : 0 < d.hi := lt_of_lt_of_le (by positivity) d₁
  have d₁' : 1 / 2 ^ 260 ≤ d.hi := le_trans (pow_le_pow' (by norm_num)) d₁
  set c : ℝ := (j : ℝ) / 64 with hc
  have c₀ : 0 ≤ c := by positivity
  have c₁ : c ≤ 1 := by rw [hc, div_le_one (by norm_num)]; exact_mod_cast j₁
  have cd : IsDouble c := by
    have : c = (j : ℤ) * 2 ^ (-6 : ℤ) := by rw [hc]; norm_num; ring
    rw [this]; exact isDouble_of_le (by rw [abs_of_nonneg j₀]; exact_mod_cast (by omega : j ≤ 2 ^ 53)) (by norm_num)
  have dl := hd.small; rw [abs_of_pos d₀] at dl
  have Ud := U_le d₀.le
  have dv₁ : 0.9999 * d.hi ≤ d.val := by unfold DD.val; linarith [neg_abs_le d.lo]
  have dv₂ : d.val ≤ 1.0001 * d.hi := by unfold DD.val; linarith [le_abs_self d.lo]
  have D₀ : 0 < d.val := by linarith
  have N₀ : 0 ≤ n.val := DD.val_nonneg hn n₀
  have small' : |n.val - c * d.val| ≤ 0.016 * d.hi := by linarith
  have Dt₁ : d.val ≤ d.val + c * n.val := by have : 0 ≤ c * n.val := mul_nonneg c₀ N₀; linarith
  have Dt₀ : 0 < d.val + c * n.val := by linarith
  have hNt' : |n.val - c * d.val| ≤ 0.0078126 * (d.val + c * n.val) := by
    have : 0.0078126 * d.val ≤ 0.0078126 * (d.val + c * n.val) := by gcongr
    linarith
  have hNt : |n.val - c * d.val| ≤ 0.0156251 * (d.val + c * n.val) := by
    have : 0 ≤ d.val + c * n.val := by linarith
    linarith
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos Dt₀, div_le_iff₀ Dt₀]
    exact hNt'
  obtain ⟨numOk, numE⟩ := atanNum_err b hn hd cd c₀ c₁ n₀ nd d₁' small'
  obtain ⟨denOk, denE, denLo, denHi⟩ := atanDen_err b hn hd cd c₀ c₁ n₀ nd d₁'
  have key : b.ddAtanT n d j = b.ddDiv (b.twoSum (b.twoSum n.hi (-(b.twoProd c d.hi).hi)).hi
      (b.rnd ((b.twoSum n.hi (-(b.twoProd c d.hi).hi)).lo + b.rnd (n.lo - b.rnd ((b.twoProd c d.hi).lo + b.prod 62 c d.lo)))))
      (b.fastTwoSum (b.fastTwoSum d.hi (b.twoProd c n.hi).hi).hi (b.rnd ((b.fastTwoSum d.hi (b.twoProd c n.hi).hi).lo
        + b.rnd (b.rnd (d.lo + (b.twoProd c n.hi).lo) + b.prod 63 c n.lo)))) := rfl
  rw [key]
  refine atanDiv_err b numOk denOk (P := 1 ≤ j) d₁ d₂ dv₁ Dt₁ hNt small' numE denE (by linarith) denHi ?_
  by_cases hj : 1 ≤ j
  · exact .inr (.inr hj)
  · have c0 : c = 0 := by rw [hc, show j = 0 by omega]; simp
    rw [atanNum_zero' b hn c0]
    rcases twoSum_self_big b hn n₀ nz with h | h
    · exact .inl h
    · exact .inr (.inl h)

end Libq

