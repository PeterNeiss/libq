module

public import Libq.Decide
public import Libq.Float

/-!
# The floating-point tiers' decisions

`fp_decide` and `dd_decide` (include/q/math/detail/tiers.hpp): where they decide, the index is the one that the true
value rounds to, in every build. A kernel's bound may be short by a quarter: their margin of 1.5 covers it.
-/

@[expose] public section

namespace Libq
open Build

/-- What follows a decided index: a slot in range, an end where the policy clamps, else the integer path (`none`).
With `inRange` (`InRange` in the code) the caller knows that every value lies in range, and nothing is checked. -/
def Out.finish (o : Out) (inRange : Bool) (j : ℤ) : Option Stored :=
  if inRange ∨ (o.first ≤ j ∧ j ≤ o.last) then some (.slot j)
  else if o.policy = .clamp then some (if j < o.first then .slot o.first else .slot o.last)
  else none

/-- What `InRange` promises of a value. -/
def Out.Holds (o : Out) (y : ℝ) : Prop := o.first ≤ o.index y ∧ o.index y ≤ o.last

theorem Out.finish_sound (o : Out) {inRange : Bool} {y : ℝ} (hy : inRange = true → o.Holds y) {s : Stored}
    (h : o.finish inRange (round o.mode (o.index y)) = some s) : s = o.correct y := by
  have := o.hr
  have hin : inRange = true → o.first ≤ round o.mode (o.index y) ∧ round o.mode (o.index y) ≤ o.last := fun hi => by
    obtain ⟨h₁, h₂⟩ := hy hi
    have a := round_mono o.mode h₁
    have b := round_mono o.mode h₂
    rw [round_int] at a b
    exact ⟨a, b⟩
  unfold Out.correct
  generalize round o.mode (o.index y) = j at *
  unfold Out.finish at h
  split_ifs at h with h₁ h₂ h₃ <;> rw [Option.some.injEq] at h <;> rw [← h, Out.store]
  · have : o.first ≤ j ∧ j ≤ o.last := h₁.elim hin id
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_left h₃, h₂]
  · have : ¬(o.first ≤ j ∧ j ≤ o.last) := fun h => h₁ (.inr h)
    rw [ite_eq_right h₃, ite_eq_left (by omega), h₂]

/-- `dyadic_notch`: both the notch's parts are powers of two. -/
def Out.Dyadic (o : Out) : Prop := o.p = 2 ^ o.p.log2 ∧ o.q = 2 ^ o.q.log2
instance (o : Out) : Decidable o.Dyadic := inferInstanceAs (Decidable (_ ∧ _))

/-- The exact factor from a value to its index. -/
noncomputable def Out.factor (o : Out) : ℝ := o.q / o.p

theorem Out.index_eq (o : Out) (y : ℝ) : o.index y = y * o.factor := by unfold Out.index Out.factor; ring

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorRing α] (b : Machine α)

/-- The same factor as the code has it: `notch_q / notch_p`, in doubles. -/
def factor (o : Out) : α := b.rnd (b.rnd o.q / b.rnd o.p)

/-- `fp_decide`, up to the index. The numbers are the places of the products that a build may fuse. -/
def fpDecide (o : Out) (v bound : α) : Option ℤ :=
  let s := b.factor o
  let c := b.rnd (1.5 * s)
  let t := b.rnd (v * s)
  let bt := if o.Dyadic then b.rnd (bound * c) else b.rnd (b.prod 0 bound c + b.prod 1 |t| (2 ^ (-51 : ℤ)))
  if o.mode.isNearest then
    let j := b.nint t
    if |b.rnd (b.prod 2 v s - j)| < b.rnd (1 / 2 - if o.Dyadic then b.prod 3 bound c else bt) then some j else none
  else
    let f := ⌊t⌋
    if bt < b.rnd (b.prod 4 v s - f) ∧ bt < b.rnd (b.rnd ((f + 1 : ℤ) : α) - b.prod 5 v s) then
      some (o.mode.fromFloor f)
    else none

/-- The largest index that `dd_decide` sizes its margin for (`most`), from the range `[lo, hi]` of its range check. -/
def ddMost (lo hi : α) : α := max (-lo) hi

/-- `dd_decide`, up to the index, from the value index as a double-double `tHi + tLo` and `c = 1.5·s`. `margin` is the
constant that the code adds to the bound, and `[lo, hi]` the output's range with some slack.
On a dyadic notch `tHi` and `tLo` are products by a power of two, which a build may fuse into the sums below: fusing
changes `tLo` only below the normal range, and the theorem holds for any `tLo`. -/
def ddDecide (o : Out) (inRange : Bool) (lo hi margin c bound tHi tLo : α) : Option ℤ :=
  let j₁ := b.nint tHi
  if inRange = false ∧ ¬(lo ≤ j₁ ∧ (j₁ : α) ≤ hi) then none
  else
    let u := b.rnd (b.rnd (tHi - j₁) + tLo)
    let bt := b.rnd (b.prod 0 bound c + margin)
    if o.mode.isNearest then
      let j₂ := b.nint u
      if |b.rnd (u - j₂)| < b.rnd (1 / 2 - bt) then some (j₁ + j₂) else none
    else
      let d := b.rnd (u - ⌊u⌋)
      if bt < d ∧ bt < b.rnd (1 - d) then some (o.mode.fromFloor (j₁ + ⌊u⌋)) else none

/-- What a quick kernel gives (`quick_parts`): the value `p + (a·e + r)`, `p` a double near it and the rest far smaller. -/
structure _root_.Libq.QuickParts (α : Type) where
  p : α
  a : α
  e : α
  r : α

/-- `dd_decide_parts`, up to the index, for the notch's factor `s`: the multiple of 2^11 nearest `p·s`, and what the last
product and the rest leave beside it, against `limit`. (The code reads the nearest integer off a sum with 1.5·2^52, for which
|u| has to be below 2^51: a kernel's low part is at most 8.5·10^-5 of its largest value, so u is below 2^50. `Check.lean`
asks it of every result.) -/
def partsDecide (o : Out) (inRange : Bool) (s limit : α) (v : QuickParts α) : Option ℤ :=
  let t := b.rnd (v.p * s)
  if inRange = false ∧ ¬|t| ≤ 5188146770730811392 then none
  else
    let j₁ : ℤ := 2048 * b.nint (t / 2048)
    let u := b.rnd (b.rnd (v.a * s) * v.e + b.rnd (b.rnd (t - j₁) + b.prod 110 v.r s))
    if o.mode.isNearest then
      let j₂ := b.nint u
      if |b.rnd (u - j₂)| < limit then some (j₁ + j₂) else none
    else
      if |b.rnd (b.rnd (u - ⌊u⌋) - 1 / 2)| < limit then some (o.mode.fromFloor (j₁ + ⌊u⌋)) else none

end Machine

namespace Build
open Machine
variable (b : Build)

/-- The notch's parts are 64-bit: what the double tier's outputs have. -/
structure _root_.Libq.Out.Small (o : Out) : Prop where
  p_lt : o.p < 2 ^ 64
  q_lt : o.q < 2 ^ 64

theorem _root_.Libq.Out.Small.factor_bounds {o : Out} (h : o.Small) :
    2 ^ (-64 : ℤ) ≤ o.factor ∧ o.factor ≤ 2 ^ (64 : ℤ) := by
  have p₁ : (1 : ℝ) ≤ o.p := by exact_mod_cast o.hp
  have q₁ : (1 : ℝ) ≤ o.q := by exact_mod_cast o.hq
  have p₂ : (o.p : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h.p_lt.le
  have q₂ : (o.q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h.q_lt.le
  unfold Out.factor
  constructor
  · rw [le_div_iff₀ (by linarith), zpow_neg]
    calc ((2 : ℝ) ^ (64 : ℤ))⁻¹ * o.p ≤ (2 ^ (64 : ℤ))⁻¹ * 2 ^ 64 := by gcongr
      _ = 1 := by norm_num
      _ ≤ _ := q₁
  · rw [div_le_iff₀ (by linarith)]
    calc (o.q : ℝ) ≤ 2 ^ 64 := q₂
      _ = 2 ^ (64 : ℤ) * 1 := by norm_num
      _ ≤ _ := by gcongr

/-- A normal rounding between its two relative ends. -/
theorem rnd_between {x : ℝ} (hx : 2 ^ (-1022 : ℤ) ≤ x) : x * (1 - U) ≤ b.rnd x ∧ b.rnd x ≤ x * (1 + U) := by
  have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) hx
  have := abs_le.1 (b.rnd_err_normal (by rwa [abs_of_pos hx₀]))
  rw [abs_of_pos hx₀] at this
  constructor <;> linarith [this.1, this.2]

/-- The code's factor is within `3.01·U` of the exact one. -/
theorem factor_err {o : Out} (h : o.Small) :
    o.factor * (1 - 3.01 * U) ≤ b.factor o ∧ b.factor o ≤ o.factor * (1 + 3.01 * U) := by
  have hU := U_val
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-65 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have small : (2 : ℝ) ^ (-65 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have p₁ : (1 : ℝ) ≤ o.p := by exact_mod_cast o.hp
  have q₁ : (1 : ℝ) ≤ o.q := by exact_mod_cast o.hq
  obtain ⟨a₁, a₂⟩ := b.rnd_between (x := o.q) (by linarith)
  obtain ⟨b₁, b₂⟩ := b.rnd_between (x := o.p) (by linarith)
  have hp₀ : 0 < b.rnd o.p := by nlinarith
  obtain ⟨f₁, f₂⟩ := h.factor_bounds
  have f₀ : 0 < o.factor := lt_of_lt_of_le (by positivity) f₁
  have fq : o.factor * o.p = o.q := by unfold Out.factor; field_simp
  -- the quotient of the rounded parts
  have x₁ : o.factor * (1 - 2 * U) ≤ b.rnd o.q / b.rnd o.p := by
    rw [le_div_iff₀ hp₀]
    calc o.factor * (1 - 2 * U) * b.rnd o.p ≤ o.factor * (1 - 2 * U) * (o.p * (1 + U)) := by
          gcongr; nlinarith
      _ = o.q * ((1 - 2 * U) * (1 + U)) := by rw [← fq]; ring
      _ ≤ o.q * (1 - U) := by gcongr; nlinarith
      _ ≤ _ := a₁
  have x₂ : b.rnd o.q / b.rnd o.p ≤ o.factor * (1 + 2.001 * U) := by
    rw [div_le_iff₀ hp₀]
    calc b.rnd o.q ≤ o.q * (1 + U) := a₂
      _ ≤ o.q * ((1 + 2.001 * U) * (1 - U)) := by gcongr; rw [hU]; norm_num
      _ = o.factor * (1 + 2.001 * U) * (o.p * (1 - U)) := by rw [← fq]; ring
      _ ≤ _ := by gcongr
  have half : (2 : ℝ) ^ (-65 : ℤ) ≤ o.factor * (1 - 2 * U) := by
    have : (2 : ℝ) ^ (-65 : ℤ) = 2 ^ (-64 : ℤ) * (1 / 2) := by
      rw [show (-65 : ℤ) = -64 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [this]
    exact mul_le_mul f₁ (by rw [hU]; norm_num) (by norm_num) f₀.le
  obtain ⟨c₁, c₂⟩ := b.rnd_between (x := b.rnd o.q / b.rnd o.p) (by linarith)
  unfold Machine.factor
  constructor
  · calc o.factor * (1 - 3.01 * U) ≤ o.factor * ((1 - 2 * U) * (1 - U)) := by gcongr; rw [hU]; norm_num
      _ = o.factor * (1 - 2 * U) * (1 - U) := by ring
      _ ≤ b.rnd o.q / b.rnd o.p * (1 - U) := by gcongr; rw [hU]; norm_num
      _ ≤ _ := c₁
  · calc _ ≤ b.rnd o.q / b.rnd o.p * (1 + U) := c₂
      _ ≤ o.factor * (1 + 2.001 * U) * (1 + U) := by gcongr
      _ = o.factor * ((1 + 2.001 * U) * (1 + U)) := by ring
      _ ≤ _ := by gcongr; rw [hU]; norm_num

/-- On a dyadic notch it is the exact one, a power of two. -/
theorem factor_dyadic {o : Out} (h : o.Small) (hd : o.Dyadic) :
    ∃ k : ℤ, -64 ≤ k ∧ o.factor = 2 ^ k ∧ b.factor o = 2 ^ k := by
  obtain ⟨hi, hk⟩ := hd
  generalize o.p.log2 = i at hi
  generalize o.q.log2 = k at hk
  have ei : b.rnd o.p = 2 ^ (i : ℤ) := by
    have : (o.p : ℝ) = 2 ^ (i : ℤ) := by rw [hi]; push_cast; simp
    rw [this]; exact b.rnd_eq (isDouble_zpow (by omega))
  have ek : b.rnd o.q = 2 ^ (k : ℤ) := by
    have : (o.q : ℝ) = 2 ^ (k : ℤ) := by rw [hk]; push_cast; simp
    rw [this]; exact b.rnd_eq (isDouble_zpow (by omega))
  have hi64 : i < 64 := by
    have := h.p_lt; rw [hi] at this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  refine ⟨k - i, by omega, ?_, ?_⟩
  · unfold Out.factor; rw [hi, hk, zpow_sub₀ (by norm_num)]; push_cast; simp
  · unfold Machine.factor
    rw [ei, ek, ← zpow_sub₀ (by norm_num)]
    exact b.rnd_eq (isDouble_zpow (by omega))

theorem η_le : 1000 * η ≤ 2 ^ (-564 : ℤ) := by
  calc 1000 * η ≤ 2 ^ (10 : ℤ) * 2 ^ (-1075 : ℤ) := by unfold η; gcongr; norm_num
    _ = 2 ^ (-1065 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- What every reading of `fp_decide`'s products satisfies: the true index lies nearer to the kernel's than a margin `E`
that the bound of the code covers. -/
theorem fp_margin {o : Out} (h : o.Small) {v bound y : ℝ} (hv : IsDouble v) (hb : 2 ^ (-500 : ℤ) ≤ bound)
    (hr : U * |v| ≤ bound) (hy : |v - y| ≤ 5 / 4 * bound) :
    ∃ E : ℝ, (∀ n, |o.index y - b.prod n v (b.factor o)| < E)
      ∧ (∀ n, |b.rnd (v * b.factor o) - b.prod n v (b.factor o)| < E)
      ∧ (o.Dyadic → ∀ n, E ≤ b.prod n bound (b.rnd (1.5 * b.factor o))
          ∧ E ≤ b.rnd (bound * b.rnd (1.5 * b.factor o)))
      ∧ (¬o.Dyadic → E ≤ b.rnd (b.prod 0 bound (b.rnd (1.5 * b.factor o))
          + b.prod 1 |b.rnd (v * b.factor o)| (2 ^ (-51 : ℤ)))) := by
  obtain ⟨f₁, f₂⟩ := h.factor_bounds
  have f₀ : 0 < o.factor := lt_of_lt_of_le (by positivity) f₁
  have hb₀ : 0 < bound := lt_of_lt_of_le (by positivity) hb
  have hη := η_pos
  have hU := U_val
  -- in notches: the bound M and the value W
  have hM : 1000 * η ≤ bound * o.factor := by
    refine η_le.trans ?_
    calc (2 : ℝ) ^ (-564 : ℤ) = 2 ^ (-500 : ℤ) * 2 ^ (-64 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  have hW : U * (|v| * o.factor) ≤ bound * o.factor := by rw [← mul_assoc]; gcongr
  have hy' : |o.index y - v * o.factor| ≤ 5 / 4 * (bound * o.factor) := by
    rw [o.index_eq, ← sub_mul, abs_mul, abs_of_pos f₀, ← mul_assoc, abs_sub_comm]; gcongr
  have hM₀ : 0 < bound * o.factor := by positivity
  have hW₀ : 0 ≤ |v| * o.factor := by positivity
  -- both readings of a product lie within `r` of the exact one
  have read : ∀ r : ℝ, (∀ x, x = v * b.factor o ∨ x = b.rnd (v * b.factor o) → |x - v * o.factor| ≤ r) →
      (∀ n, |o.index y - b.prod n v (b.factor o)| ≤ 5 / 4 * (bound * o.factor) + r)
        ∧ ∀ n, |b.rnd (v * b.factor o) - b.prod n v (b.factor o)| ≤ 2 * r := fun r hx => by
    have hp : ∀ n, |b.prod n v (b.factor o) - v * o.factor| ≤ r := fun n => by
      apply hx; unfold Machine.prod; split_ifs <;> simp
    constructor <;> intro n
    · calc _ = |(o.index y - v * o.factor) - (b.prod n v (b.factor o) - v * o.factor)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add hy' (hp n))
    · calc _ = |(b.rnd (v * b.factor o) - v * o.factor) - (b.prod n v (b.factor o) - v * o.factor)| := by
            congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith [hx _ (.inr rfl), hp n])
  by_cases hd : o.Dyadic
  · obtain ⟨k, hk, e₁, e₂⟩ := b.factor_dyadic h hd
    have hc : b.rnd (1.5 * b.factor o) = 1.5 * o.factor := by
      rw [e₂, e₁]
      refine b.rnd_eq ⟨3, k - 1, by norm_num, by omega, ?_⟩
      rw [zpow_sub₀ (by norm_num)]; push_cast; norm_num; ring
    obtain ⟨r₁, r₂⟩ := read η (by
      rintro x (rfl | rfl)
      · rw [e₁, e₂]; simp [hη.le]
      · rw [e₁, e₂]; exact b.rnd_mul_zpow hv k)
    refine ⟨5 / 4 * (bound * o.factor) + 3 * η, fun n => by linarith [r₁ n], fun n => by linarith [r₂ n],
      fun _ n => ?_, fun hn => absurd hd hn⟩
    have e : bound * (1.5 * o.factor) = 1.5 * (bound * o.factor) := by ring
    rw [hc, e]
    have a₁ := abs_le.1 (b.prod_err n bound (1.5 * o.factor))
    have a₂ := abs_le.1 (b.rnd_err (bound * (1.5 * o.factor)))
    rw [e, abs_of_pos (by positivity), hU] at a₁ a₂
    constructor <;> linarith [a₁.1, a₂.1]
  · obtain ⟨s₁, s₂⟩ := b.factor_err h
    set s := b.factor o with hs
    have s₀ : 0 < s := lt_of_lt_of_le (mul_pos f₀ (by rw [hU]; norm_num)) s₁
    -- v·s against v·factor
    have v₁ : |v * s - v * o.factor| ≤ 3.01 * U * (|v| * o.factor) := by
      rw [← mul_sub, abs_mul]
      have : |s - o.factor| ≤ 3.01 * U * o.factor := abs_le.2 ⟨by linarith, by linarith⟩
      calc |v| * |s - o.factor| ≤ |v| * (3.01 * U * o.factor) := by gcongr
        _ = _ := by ring
    have v₂ : |v * s| ≤ (1 + 3.01 * U) * (|v| * o.factor) := by
      rw [abs_mul, abs_of_pos s₀]
      calc |v| * s ≤ |v| * (o.factor * (1 + 3.01 * U)) := by gcongr
        _ = _ := by ring
    have v₃ : (1 - 3.01 * U) * (|v| * o.factor) ≤ |v * s| := by
      rw [abs_mul, abs_of_pos s₀]
      calc _ = |v| * (o.factor * (1 - 3.01 * U)) := by ring
        _ ≤ _ := by gcongr
    have v₄ := b.rnd_err (v * s)
    obtain ⟨r₁, r₂⟩ := read (4.02 * U * (|v| * o.factor) + η) (by
      rintro x (rfl | rfl)
      · rw [hU] at v₁ ⊢; linarith
      · calc |b.rnd (v * s) - v * o.factor| = |(b.rnd (v * s) - v * s) + (v * s - v * o.factor)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by rw [U_val] at *; linarith)
    refine ⟨5 / 4 * (bound * o.factor) + 4.03 * U * (|v| * o.factor) + 2 * η, fun n => ?_, fun n => ?_,
      fun hn => absurd hn hd, fun _ => ?_⟩
    · have := r₁ n; rw [U_val] at *; linarith
    · have := b.prod_err n v s
      have : |b.rnd (v * s) - b.prod n v s| ≤ U * |v * s| + η := by
        unfold Machine.prod; split_ifs
        · exact v₄
        · rw [sub_self, abs_zero]; positivity
      rw [U_val] at *; linarith
    · -- the code's bound: 1.5 times M, and 2^-51 of the index
      have c₁ : 1.5 * o.factor * (1 - 4.02 * U) ≤ b.rnd (1.5 * s) := by
        have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1.5 * s := by
          have e : (2 : ℝ) ^ (-64 : ℤ) / 2 ≤ s := by
            calc (2 : ℝ) ^ (-64 : ℤ) / 2 = 2 ^ (-64 : ℤ) * (1 / 2) := by ring
              _ ≤ o.factor * (1 - 3.01 * U) := mul_le_mul f₁ (by rw [hU]; norm_num) (by norm_num) f₀.le
              _ ≤ s := s₁
          have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-64 : ℤ) / 2 := by
            have : (2 : ℝ) ^ (-64 : ℤ) / 2 = 2 ^ (-65 : ℤ) := by
              rw [show (-65 : ℤ) = -64 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
            rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          linarith
        refine le_trans ?_ (b.rnd_between tiny).1
        calc _ ≤ 1.5 * (o.factor * (1 - 3.01 * U)) * (1 - U) := by rw [hU]; linarith
          _ ≤ _ := by gcongr; rw [hU]; norm_num
      set c := b.rnd (1.5 * s)
      have c₂ : 1.5 * (1 - 4.02 * U) * (bound * o.factor) ≤ bound * c := by
        calc _ = bound * (1.5 * o.factor * (1 - 4.02 * U)) := by ring
          _ ≤ _ := by gcongr
      have p₀ := (abs_le.1 (b.prod_err 0 bound c)).1
      rw [abs_of_pos (lt_of_lt_of_le (mul_pos (by rw [hU]; norm_num) hM₀) c₂)] at p₀
      have t₁ : |v * s| - U * |v * s| - η ≤ |b.rnd (v * s)| := by
        have := abs_sub_abs_le_abs_sub (v * s) (b.rnd (v * s))
        rw [abs_sub_comm] at this; linarith
      set t := b.rnd (v * s)
      have p₁ := (abs_le.1 (b.prod_err 1 |t| (2 ^ (-51 : ℤ)))).1
      have e₅₁ : (2 : ℝ) ^ (-51 : ℤ) = 4 * U := by rw [hU]; norm_num
      rw [abs_of_nonneg (by positivity)] at p₁
      rw [e₅₁] at p₁ ⊢
      have t₀ := abs_nonneg t
      generalize |t| = T at *
      generalize b.prod 0 bound c = P at *
      generalize b.prod 1 T (4 * U) = P' at *
      generalize bound * c = C at *
      generalize |v * s| = V at *
      generalize |v| * o.factor = W at *
      generalize bound * o.factor = M at *
      have sum : 1.3 * M + 4.031 * U * W + 4 * η ≤ P + P' := by rw [U_val] at *; linarith
      have pos : 0 ≤ P + P' := by
        have : 0 ≤ 4.031 * U * W := by have := U_pos; positivity
        linarith
      have q₁ := (abs_le.1 (b.rnd_err (P + P'))).1
      rw [abs_of_nonneg pos] at q₁
      rw [U_val] at *
      linarith

/-- **`fp_decide` is sound** in every build: the index it gives is the rounded true value. -/
theorem fpDecide_sound {o : Out} (h : o.Small) {v bound y : ℝ} (hv : IsDouble v) (hb : 2 ^ (-500 : ℤ) ≤ bound)
    (hr : U * |v| ≤ bound) (hy : |v - y| ≤ 5 / 4 * bound) {j : ℤ} (hj : b.fpDecide o v bound = some j) :
    j = round o.mode (o.index y) := by
  obtain ⟨E, e₁, e₂, e₃, e₄⟩ := b.fp_margin h hv hb hr hy
  simp only [fpDecide] at hj
  set s := b.factor o
  set c := b.rnd (1.5 * s)
  set t := b.rnd (v * s) with ht
  set bt := if o.Dyadic then b.rnd (bound * c) else b.rnd (b.prod 0 bound c + b.prod 1 |t| (2 ^ (-51 : ℤ))) with hbt
  have hE : E ≤ bt := by
    rw [hbt]; split_ifs with hd
    · exact (e₃ hd 0).2
    · exact e₄ hd
  have hE' : E ≤ if o.Dyadic then b.prod 3 bound c else bt := by
    split_ifs with hd
    · exact (e₃ hd 3).1
    · exact hE
  have bt_double : IsDouble bt := by rw [hbt]; split_ifs <;> exact b.rnd_double _
  by_cases hm : o.mode.isNearest = true
  · simp only [hm, ite_true] at hj
    split_ifs at hj with hd ht' ht' <;> rw [Option.some.injEq] at hj <;> rw [← hj]
    all_goals
      refine (round_near hm ?_).symm
      simp only [hd, ite_true, ite_false] at hE'
      obtain ⟨lo, hi⟩ := abs_le.1 (b.abs_le_of_rnd ht')
      obtain ⟨a₁, a₂⟩ := abs_lt.1 (e₁ 2)
      rw [abs_lt]; constructor <;> linarith
  · have hm' : o.mode.isNearest = false := by simpa using hm
    simp only [hm', Bool.false_eq_true, ite_false] at hj
    split_ifs at hj with hc
    rw [Option.some.injEq] at hj
    rw [← hj]
    obtain ⟨c₁, c₂⟩ := hc
    have lo := b.le_of_lt_rnd bt_double c₁
    have hi := b.le_of_lt_rnd bt_double c₂
    obtain ⟨a₁, a₂⟩ := abs_lt.1 (e₁ 4)
    obtain ⟨a₃, a₄⟩ := abs_lt.1 (e₁ 5)
    -- ⌊t⌋ + 1 is a double: past 2^53 the index is an integer and the first test fails
    have small : |t| < 2 ^ 53 := by
      by_contra hc
      push Not at hc
      obtain ⟨n, hn⟩ := (b.rnd_double (v * s)).int_of_le hc
      rw [← ht] at hn
      have hf : ((⌊t⌋ : ℤ) : ℝ) = t := by rw [hn, Int.floor_intCast]
      have := abs_lt.1 (e₂ 4)
      linarith [this.1]
    obtain ⟨t₁, t₂⟩ := abs_lt.1 small
    have f_le : |⌊t⌋ + 1| ≤ 2 ^ 53 := by
      have u₁ : ⌊t⌋ < 2 ^ 53 := Int.floor_lt.2 (by norm_num; linarith)
      have u₂ : -2 ^ 53 ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; linarith)
      rw [abs_le]; constructor <;> omega
    rw [b.rnd_eq (isDouble_int f_le)] at hi
    push_cast at hi
    exact (round_inside hm' (by linarith) (by linarith)).symm

/-! ## `dd_decide` -/

theorem η_le_U : 1000000 * η ≤ U * U := by
  calc 1000000 * η ≤ 2 ^ (20 : ℤ) * 2 ^ (-1075 : ℤ) := by unfold η; gcongr; norm_num
    _ = 2 ^ (-1055 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    _ ≤ 2 ^ (-106 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ = U * U := by unfold U; rw [← zpow_add₀ (by norm_num)]; norm_num

/-- What `dd_decide` needs of its constants and of the double-double it decides.
`ε` is the part of the margin for the notch's rounding: `2^-100` of the largest index, or 0 on a dyadic notch.
`W` bounds the low part: `2^-53` of the largest index, or 0 where the kernel's bound pays for its rounding, as one does that
leaves its sum as it is. -/
structure DdInput (o : Out) (margin c bound tHi tLo ε W y : ℝ) : Prop where
  c_ge : 1.49 * o.factor ≤ c
  bound_nonneg : 0 ≤ bound
  ε_nonneg : 0 ≤ ε
  W_nonneg : 0 ≤ W
  /-- The code's margin is at least 0.99 of `ε + (W + 2)·2^-52`. -/
  margin_ge : 0.99 * (ε + (W + 2) * (2 * U)) ≤ margin
  tHi_double : IsDouble tHi
  tLo_le : U * |tLo| ≤ U * (1.001 * W + 2 * U) + 0.2 * (bound * o.factor)
  /-- The double-double may be off by the kernel's bound and a quarter of it, by three quarters of `ε`, and by 2^-53 of a
  notch. The last is what makes room for the integer path (`DDCall.lean`). -/
  close : |tHi + tLo - o.index y| ≤ 5 / 4 * (bound * o.factor) + 3 / 4 * ε + U

/-- **`dd_decide` is sound** in every build: the index it gives is the rounded true value. -/
theorem ddDecide_sound {o : Out} {inRange : Bool} {lo hi margin c bound tHi tLo ε W y : ℝ}
    (h : DdInput o margin c bound tHi tLo ε W y) {j : ℤ}
    (hj : b.ddDecide o inRange lo hi margin c bound tHi tLo = some j) : j = round o.mode (o.index y) := by
  obtain ⟨hc, hb, hε, W₀, hmar, hT, hL, hy⟩ := h
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_U
  have f₀ : 0 < o.factor := by
    have := o.hp; have := o.hq
    unfold Out.factor; positivity
  have M₀ : 0 ≤ bound * o.factor := by positivity
  simp only [ddDecide] at hj
  split at hj
  · cases hj
  have near₁ := abs_le.1 (b.nint_near tHi)
  have r₀ : b.rnd (tHi - b.nint tHi) = tHi - b.nint tHi := b.rnd_eq (hT.sub_int (b.nint_near tHi))
  rw [r₀] at hj
  set j₁ := b.nint tHi
  -- u, and what its rounding loses
  have u₁ := b.rnd_err (tHi - j₁ + tLo)
  have u₂ := b.rnd_double (tHi - j₁ + tLo)
  set u := b.rnd (tHi - j₁ + tLo)
  have sum : |tHi - j₁ + tLo| ≤ 1 / 2 + |tLo| := (abs_add_le _ _).trans (add_le_add (abs_le.2 near₁) le_rfl)
  have u₃ : |u - (tHi - j₁ + tLo)| ≤ U * (0.52 + 1.001 * W) + 0.2 * (bound * o.factor) := by
    have : U * |tHi - j₁ + tLo| ≤ U * (1 / 2 + |tLo|) := by have := U_pos; gcongr
    rw [U_val] at *; linarith
  -- the bound of the code from below
  have hbt : 1.46 * (bound * o.factor) + 0.98 * ε + 1.9 * U * (W + 2) ≤ b.rnd (b.prod 0 bound c + margin) := by
    have c₁ : 1.49 * (bound * o.factor) ≤ bound * c := by
      calc _ = bound * (1.49 * o.factor) := by ring
        _ ≤ _ := by gcongr
    have p₀ := (abs_le.1 (b.prod_err 0 bound c)).1
    rw [abs_of_nonneg (by linarith)] at p₀
    generalize b.prod 0 bound c = P at *
    generalize bound * c = C at *
    generalize bound * o.factor = M at *
    have s₀ : 0 ≤ P + margin := by rw [U_val] at *; linarith
    have s₁ := (abs_le.1 (b.rnd_err (P + margin))).1
    rw [abs_of_nonneg s₀] at s₁
    rw [U_val] at *; linarith
  have bt_double := b.rnd_double (b.prod 0 bound c + margin)
  generalize b.rnd (b.prod 0 bound c + margin) = bt at *
  obtain ⟨y₁, y₂⟩ := abs_le.1 hy
  obtain ⟨u₄, u₅⟩ := abs_le.1 u₃
  by_cases hm : o.mode.isNearest = true
  · simp only [hm, ite_true] at hj
    have d₀ : b.rnd (u - b.nint u) = u - b.nint u := b.rnd_eq (u₂.sub_int (b.nint_near u))
    have dd : IsDouble (u - b.nint u) := u₂.sub_int (b.nint_near u)
    rw [d₀] at hj
    split_ifs at hj with ht
    rw [Option.some.injEq] at hj
    rw [← hj]
    obtain ⟨t₁, t₂⟩ := abs_le.1 (b.le_of_lt_rnd dd.abs ht)
    refine (round_near hm ?_).symm
    push_cast
    rw [abs_lt]; rw [U_val] at *; constructor <;> linarith
  · have hm' : o.mode.isNearest = false := by simpa using hm
    simp only [hm', Bool.false_eq_true, ite_false] at hj
    split_ifs at hj with hc'
    rw [Option.some.injEq] at hj
    rw [← hj]
    obtain ⟨c₁, c₂⟩ := hc'
    have c₃ := b.le_of_lt_rnd bt_double c₂
    have l₁ := Int.floor_le u
    have l₂ := Int.lt_floor_add_one u
    have e := abs_le.1 (b.rnd_err (u - ⌊u⌋))
    rw [abs_of_nonneg (by linarith)] at e
    refine (round_inside hm' ?_ ?_).symm <;> push_cast <;> rw [U_val] at * <;> linarith [e.1, e.2]

/-- A double less the nearest multiple of 2^11 is a double. -/
theorem _root_.Libq.IsDouble.sub_2048 {t : ℝ} (h : IsDouble t) {n : ℤ} (hn : |t - 2048 * n| ≤ 1024) : IsDouble (t - 2048 * n) := by
  -- the difference is no larger than t
  have small : |t - 2048 * n| ≤ |t| := by
    rcases eq_or_ne n 0 with rfl | n₀
    · simp
    have n₁ : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n₀
    have a₁ := abs_sub_abs_le_abs_sub (2048 * (n : ℝ)) t
    rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2048)] at a₁
    linarith
  obtain ⟨m, e, hm, he, rfl⟩ := h
  rcases le_or_gt 11 e with e₁ | e₁
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = 11 + k := ⟨(e - 11).toNat, by omega⟩
    have e₂ : (m : ℝ) * 2 ^ (11 + (k : ℤ)) - 2048 * n = ((2048 * (m * 2 ^ k - n) : ℤ) : ℝ) := by
      rw [zpow_add₀ (by norm_num), zpow_natCast]; push_cast; norm_num; ring
    rw [e₂] at hn ⊢
    have : |2048 * (m * 2 ^ k - n)| ≤ 1024 := by exact_mod_cast hn
    have z : m * 2 ^ k - n = 0 := by
      rw [abs_le] at this; omega
    rw [z]; simpa using isDouble_zero
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 11 - e := ⟨(11 - e).toNat, by omega⟩
    have p₀ : (0 : ℝ) < 2 ^ e := by positivity
    have e₂ : (m : ℝ) * 2 ^ e - 2048 * n = ((m - n * 2 ^ k : ℤ) : ℝ) * 2 ^ e := by
      have : (2048 : ℝ) = 2 ^ k * 2 ^ e := by
        rw [← zpow_natCast, hk, ← zpow_add₀ (by norm_num)]; norm_num
      rw [this]; push_cast; ring
    rw [e₂] at small ⊢
    rw [abs_mul, abs_mul, abs_of_pos p₀] at small
    have := le_of_mul_le_mul_right small p₀
    have : |m - n * 2 ^ k| ≤ |m| := by exact_mod_cast this
    exact ⟨_, e, by omega, he, rfl⟩

/-- What `dd_decide_parts` needs, for a dyadic notch of factor `f`: the parts' sum and the roundings at the size of the
rest within `B`, and a limit that leaves `B` and 2^-41 to the half notch. -/
structure PartsInput (o : Out) (f limit : ℝ) (v : QuickParts ℝ) (B y : ℝ) : Prop where
  pow : ∃ k : ℤ, f = 2 ^ k
  p_double : IsDouble v.p
  a_double : IsDouble v.a
  r_double : IsDouble v.r
  close : |(v.p + (v.a * v.e + v.r)) * f - o.index y| + U * (|v.r * f| + |(v.a * v.e + v.r) * f|) ≤ B
  e_le : |v.e| ≤ 2 ^ 100
  B_le : B ≤ 1
  limit_le : limit ≤ 1 / 2 - 1.0001 * B - 1 / 2 ^ 41

/-- **`dd_decide_parts` is sound** in every build. -/
theorem partsDecide_sound {o : Out} {inRange : Bool} {f limit B y : ℝ} {v : QuickParts ℝ} (h : PartsInput o f limit v B y) {j : ℤ}
    (hj : b.partsDecide o inRange f limit v = some j) : j = round o.mode (o.index y) := by
  obtain ⟨⟨k, hk⟩, dp, da, dr, hy, he, hB, hl⟩ := h
  have hU := U_val
  have hη := η_pos
  have hη' : η ≤ 1e-30 := by
    have := Build.η_le
    have e : (2 : ℝ) ^ (-564 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have t : (2 : ℝ) ^ (-100 : ℤ) ≤ 1e-30 := by norm_num
    have η₁ : η ≤ 1000 * η := by linarith
    exact ((η₁.trans this).trans e).trans t
  -- the scaled parts are exact, but below the normal range
  have t₁ : |b.rnd (v.p * f) - v.p * f| ≤ η := by rw [hk]; exact b.rnd_mul_zpow dp k
  have a₁ : |b.rnd (v.a * f) - v.a * f| ≤ η := by rw [hk]; exact b.rnd_mul_zpow da k
  have dt := b.rnd_double (v.p * f)
  simp only [partsDecide] at hj
  split at hj
  · cases hj
  set t := b.rnd (v.p * f)
  set A := b.rnd (v.a * f)
  set n := b.nint (t / 2048)
  have near : |t - 2048 * n| ≤ 1024 := by
    have := b.nint_near (t / 2048)
    rw [show t - 2048 * (n : ℝ) = 2048 * (t / 2048 - n) by ring, abs_mul, abs_of_pos (by norm_num)]; linarith
  have cast : ((2048 * n : ℤ) : ℝ) = 2048 * n := by push_cast; ring
  rw [cast, b.rnd_eq (dt.sub_2048 near)] at hj
  set h := t - 2048 * (n : ℝ)
  -- the rest, scaled
  have r₁ : |b.prod 110 v.r f - v.r * f| ≤ η := by
    unfold Machine.prod
    split_ifs
    · rw [sub_self, abs_zero]; exact hη.le
    · rw [hk]; exact b.rnd_mul_zpow dr k
  set R := b.prod 110 v.r f
  have g₁ := b.rnd_err (h + R)
  have g₂ := abs_add_le h R
  have R₁ := abs_sub_abs_le_abs_sub R (v.r * f)
  set g := b.rnd (h + R)
  have ζ : η * 2 ^ 100 ≤ 1e-30 := by
    have := Build.η_le
    have e : (2 : ℝ) ^ (-564 : ℤ) ≤ 2 ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ (-564 : ℤ) = z at *
    norm_num at e ⊢; linarith
  have ae : |A * v.e - v.a * f * v.e| ≤ η * 2 ^ 100 := by
    rw [← sub_mul, abs_mul]
    gcongr
  have u₁ := b.rnd_err (A * v.e + g)
  have u₂ := b.rnd_double (A * v.e + g)
  set u := b.rnd (A * v.e + g)
  -- u against the exact rest
  set W := (v.a * v.e + v.r) * f with hW
  have near_g : |A * v.e + g - (h + W)| ≤ U * (1024 + |v.r * f| + η) + 2 * η + η * 2 ^ 100 := by
    have e : A * v.e + g - (h + W) = (A * v.e - v.a * f * v.e) + (g - (h + R)) + (R - v.r * f) := by rw [hW]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have : U * |h + R| ≤ U * (1024 + |v.r * f| + η) := by
      have := U_pos; gcongr; linarith
    linarith
  have F₀ := abs_nonneg (v.r * f)
  have W₀ := abs_nonneg W
  have X₀ := abs_nonneg ((v.p + (v.a * v.e + v.r)) * f - o.index y)
  have sizes : U * |v.r * f| ≤ 1 ∧ U * |W| ≤ 1 := by
    have U₀ := U_pos
    have h₁ : 0 ≤ U * |v.r * f| := by positivity
    have h₂ : 0 ≤ U * |W| := by positivity
    rw [mul_add] at hy
    constructor <;> linarith
  -- j₁ + u against the true index
  have total : |((2048 * n : ℤ) : ℝ) + u - o.index y| ≤ 1.0001 * B + 1 / 2 ^ 41 - 4 * U := by
    have big : |A * v.e + g| ≤ 1024 + |W| + |A * v.e + g - (h + W)| := by
      calc |A * v.e + g| = |(A * v.e + g - (h + W)) + h + W| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith [abs_add_le (A * v.e + g - (h + W)) h])
    have e : ((2048 * n : ℤ) : ℝ) + u - o.index y = (t - v.p * f) + (u - (A * v.e + g)) + (A * v.e + g - (h + W))
        + ((v.p + (v.a * v.e + v.r)) * f - o.index y) := by rw [cast, hW]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    have m : U * |A * v.e + g| ≤ U * (1024 + |W| + |A * v.e + g - (h + W)|) := by have := U_pos; gcongr
    obtain ⟨z₁, z₂⟩ := sizes
    rw [mul_add] at hy
    generalize |A * v.e + g - (h + W)| = Z at *
    generalize |v.r * f| = F at *
    generalize |W| = G at *
    generalize |(v.p + (v.a * v.e + v.r)) * f - o.index y| = X at *
    rw [hU] at *; linarith
  obtain ⟨y₁, y₂⟩ := abs_le.1 total
  by_cases hm : o.mode.isNearest = true
  · simp only [hm, ite_true] at hj
    rw [b.rnd_eq (u₂.sub_int (b.nint_near u))] at hj
    split_ifs at hj with ht
    rw [Option.some.injEq] at hj
    rw [← hj]
    obtain ⟨c₁, c₂⟩ := abs_lt.1 ht
    refine (round_near hm ?_).symm
    rw [Int.cast_add, abs_lt]
    rw [hU] at *; constructor <;> linarith
  · have hm' : o.mode.isNearest = false := by simpa using hm
    simp only [hm', Bool.false_eq_true, ite_false] at hj
    split_ifs at hj with ht
    rw [Option.some.injEq] at hj
    rw [← hj]
    have l₁ := Int.floor_le u
    have l₂ := Int.lt_floor_add_one u
    have e₁ := b.rnd_err (u - ⌊u⌋)
    rw [abs_of_nonneg (by linarith : 0 ≤ u - ⌊u⌋)] at e₁
    set q := b.rnd (u - ⌊u⌋)
    have e₂ := b.rnd_err (q - 1 / 2)
    obtain ⟨e₃, e₄⟩ := abs_le.1 e₁
    have q₂ : |q - 1 / 2| ≤ 1 := by rw [abs_le]; rw [hU] at *; constructor <;> linarith
    have e₅ : U * |q - 1 / 2| ≤ U := by have := U_pos; nlinarith
    obtain ⟨e₆, e₇⟩ := abs_le.1 e₂
    obtain ⟨c₁, c₂⟩ := abs_lt.1 ht
    refine (round_inside hm' ?_ ?_).symm <;> rw [Int.cast_add] <;> rw [hU] at * <;> linarith

end Build
end Libq
