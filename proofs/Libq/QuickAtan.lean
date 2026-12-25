module

public import Libq.AtanDDRes
public import Libq.QuickTrig

/-!
# The quick kernel of atan

`quick_atan_value` (include/q/math/detail/dd.hpp) of a double x, |x| ≤ 2^45: a point c next to |x| from a table, one
quotient t = (|x| − c)/(1 + c·|x|) with what it leaves, and the sum in parts. In every build the value lies within
`3.1·10^-22`.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The points -/

/-- The point c of entry i is A·2^O/2^13: the middle of the i-th 32nd of an octave from 2^-7 on, and 128 at the end. -/
def atanPointA (i : ℕ) : ℕ := if i = 449 then 128 else 65 + 2 * ((i - 1) % 32)
def atanPointO (i : ℕ) : ℕ := if i = 449 then 13 else (i - 1) / 32
def atanPoint (i : ℕ) : ℚ := if i = 0 then 0 else atanPointA i * 2 ^ atanPointO i / 2 ^ 13
/-- atan c at scale 136, past 1 by π/2 − atan(1/c). -/
def quickAtanFixed (i : ℕ) : ℤ :=
  if i = 0 then 0
  else if atanPointO i < 7 then atanFixed 136 (atanPointA i * 2 ^ (123 + atanPointO i))
  else piQ 135 - atanFixed 136 (2 ^ 272 / (atanPointA i * 2 ^ (123 + atanPointO i)))
/-- Where the k-th 32nd begins. -/
def atanEdge (k : ℕ) : ℚ := (32 + (k % 32 : ℕ)) * 2 ^ (k / 32) / 2 ^ 12

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

def quickAtanTable (i : ℕ) : DD α := b.ofFixed (quickAtanFixed i) 136
/-- The entry for a = |x|, which the code reads off a's first bits. -/
def quickAtanIndex (a : α) : ℕ :=
  if a < 1 / 128 then 0 else if 128 ≤ a then 449 else Nat.findGreatest (fun k => ((atanEdge k : ℚ) : α) ≤ a) 447 + 1
/-- From the point c, its angle `t`, the double |x| and x's sign. -/
def quickAtanAt (c : α) (t : DD α) (a sg : α) : QuickParts α :=
  let u := b.rnd (a - c) * sg
  let vh := b.rnd (a * c + 1)
  let vl := b.rnd (a * c + b.rnd (1 - vh))
  let w := b.rnd (1 / vh)
  let th := b.rnd (u * w)
  let z := b.rnd (th * th)
  let s := b.fastTwoSum (t.hi * sg) th
  ⟨s.hi, b.rnd (-th * vl + b.rnd (-th * vh + u)), w,
    b.rnd (-b.rnd (th * z) * b.horner b.leanAtanCoef z 4 1 + b.rnd (s.lo + t.lo * sg))⟩
/-- `quick_atan_value`, with the table as an argument: `Check.lean` computes it once. -/
def quickAtanPartsWith (table : ℕ → DD α) (x : α) : QuickParts α :=
  let i := quickAtanIndex |x|
  b.quickAtanAt (atanPoint i : ℚ) (table i) |x| (if x < 0 then -1 else 1)
def quickAtanParts : α → QuickParts α := b.quickAtanPartsWith b.quickAtanTable
/-- Its value as a pair. -/
def quickAtan (x : α) : DD α :=
  let v := b.quickAtanParts x
  ⟨v.p, b.rnd (v.a * v.e + v.r)⟩

end Machine

/-! ## The table -/

theorem atanPointA_le (i : ℕ) : 65 ≤ atanPointA i ∧ atanPointA i ≤ 128 := by unfold atanPointA; split_ifs <;> omega

set_option exponentiation.threshold 300 in
theorem quickAtanTable_near (b : Build) {i : ℕ} (hi : i ≤ 449) :
    (b.quickAtanTable i).Near (arctan ((atanPoint i : ℚ) : ℝ)) (1.61 / 2 ^ 105) := by
  have P : (0 : ℝ) < 2 ^ 136 := by positivity
  have π₁ := pi_lt_d4; have π₀ := pi_gt_d4
  have scale : ∀ y : ℤ, ∀ w : ℝ, |(y : ℝ) - w * 2 ^ 136| ≤ 7 → |(y : ℝ) / 2 ^ 136 - w| ≤ 7 / 2 ^ 136 := fun y w h => by
    rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, mul_comm]; exact h
  have bnd : |arctan ((atanPoint i : ℚ) : ℝ)| ≤ 1.5709 := by
    rw [abs_le]; constructor <;> linarith [arctan_lt_pi_div_two ((atanPoint i : ℚ) : ℝ), neg_pi_div_two_lt_arctan ((atanPoint i : ℚ) : ℝ)]
  refine near_fixed b (by norm_num) (δ := 7 / 2 ^ 136) (V := 1.5709) (scale _ _ ?_) bnd (by norm_num)
  unfold quickAtanFixed
  rcases Nat.eq_zero_or_pos i with rfl | i₀
  · simp [atanPoint]
  obtain ⟨A₀, A₁⟩ := atanPointA_le i
  have A₀' : (65 : ℝ) ≤ atanPointA i := by exact_mod_cast A₀
  have A₁' : (atanPointA i : ℝ) ≤ 128 := by exact_mod_cast A₁
  set A := atanPointA i
  have O₁ : atanPointO i ≤ 13 := by unfold atanPointO; split_ifs <;> omega
  have cv : ((atanPoint i : ℚ) : ℝ) = A * 2 ^ atanPointO i / 2 ^ 13 := by
    unfold atanPoint; rw [ite_eq_right i₀.ne']; push_cast; rfl
  rw [cv]
  set O := atanPointO i
  rw [ite_eq_right i₀.ne']
  have fx : (((A : ℤ) * 2 ^ (123 + O) : ℤ) : ℝ) = (A : ℝ) * 2 ^ O / 2 ^ 13 * 2 ^ 136 := by
    push_cast; rw [pow_add]; norm_num; ring
  split_ifs with h
  · have c₁ : |(A : ℝ) * 2 ^ O / 2 ^ 13| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      have O₂ : (2 : ℝ) ^ O ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (A : ℝ) * 2 ^ O ≤ 128 * 2 ^ 6 := by gcongr
        _ = 2 ^ 13 := by norm_num
    have e := atanFixed_err (S := 136) (by norm_num) (by norm_num) c₁ (by norm_num) (le_of_eq (by rw [abs_eq_zero, sub_eq_zero]; exact fx) :
      |(((A : ℤ) * 2 ^ (123 + O) : ℤ) : ℝ) - (A : ℝ) * 2 ^ O / 2 ^ 13 * 2 ^ 136| ≤ 0)
    linarith
  · set c := (A : ℝ) * 2 ^ O / 2 ^ 13 with hc
    have c₁ : 1 ≤ c := by
      rw [hc, le_div_iff₀ (by positivity)]
      have O₂ : (2 : ℝ) ^ 7 ≤ 2 ^ O := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (1 : ℝ) * 2 ^ 13 ≤ 65 * 2 ^ 7 := by norm_num
        _ ≤ _ := by gcongr
    have c₀ : 0 < c := by linarith
    -- 1/c, cut
    set d : ℤ := (A : ℤ) * 2 ^ (123 + O) with hd
    have d₀ : 0 < d := by have : 0 < A := by omega
                          rw [hd]; positivity
    have q := Int.emod_add_mul_ediv (2 ^ 272) d
    have q₁ := Int.emod_nonneg (2 ^ 272) d₀.ne'
    have q₂ := Int.emod_lt_of_pos (2 ^ 272) d₀
    have near : |((2 ^ 272 / d : ℤ) : ℝ) - 1 / c * 2 ^ 136| ≤ 1 := by
      have e : (1 / c * 2 ^ 136 : ℝ) = 2 ^ 272 / d := by
        rw [fx]; field_simp
      have dr : (0 : ℝ) < d := by exact_mod_cast d₀
      have q' : ((2 ^ 272 % d : ℤ) : ℝ) + d * ((2 ^ 272 / d : ℤ) : ℝ) = 2 ^ 272 := by exact_mod_cast q
      have q₁' : (0 : ℝ) ≤ ((2 ^ 272 % d : ℤ) : ℝ) := by exact_mod_cast q₁
      have q₂' : ((2 ^ 272 % d : ℤ) : ℝ) ≤ d := by exact_mod_cast q₂.le
      rw [e, ← q', add_div, mul_div_cancel_left₀ _ dr.ne',
        show ∀ x y : ℝ, x - (y + x) = -y from fun x y => by ring, abs_neg, abs_of_nonneg (by positivity)]
      rwa [div_le_one dr]
    have i₁ : |1 / c| ≤ 1 := by rw [abs_of_pos (by positivity), div_le_one c₀]; exact c₁
    have e := atanFixed_err (S := 136) (by norm_num) (by norm_num) i₁ (by norm_num) near
    have p₁ := piQ_err 135
    have inv := arctan_inv_of_pos c₀
    rw [← one_div] at inv
    rw [inv] at e
    generalize atanFixed 136 (2 ^ 272 / d) = F at *
    push_cast
    have h135 : |(piQ 135 : ℝ) - π / 2 * 2 ^ 136| ≤ 1 := by
      rw [show π / 2 * 2 ^ 136 = π * 2 ^ 135 by ring]; exact p₁
    calc _ = |((piQ 135 : ℝ) - π / 2 * 2 ^ 136) - (F - (π / 2 - arctan c) * 2 ^ 136)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ 1 + (1 + 5) := add_le_add h135 e
      _ = 7 := by norm_num

/-! ## The entry -/

/-- What the choice of c gives: |x| − c is a double, and t at most 1/128. -/
theorem quickAtanIndex_near {a : ℝ} (da : IsDouble a) (a₀ : 0 ≤ a) (a₁ : a ≤ 2 ^ 45) :
    Machine.quickAtanIndex a ≤ 449 ∧ (((atanPoint (Machine.quickAtanIndex a) : ℚ) : ℝ) = 0 ∨ 65 / 8192 ≤ ((atanPoint (Machine.quickAtanIndex a) : ℚ) : ℝ))
      ∧ ((atanPoint (Machine.quickAtanIndex a) : ℚ) : ℝ) ≤ 128 ∧ IsDouble (a - ((atanPoint (Machine.quickAtanIndex a) : ℚ) : ℝ))
      ∧ |a - ((atanPoint (Machine.quickAtanIndex a) : ℚ) : ℝ)| ≤ (1 + a * ((atanPoint (Machine.quickAtanIndex a) : ℚ) : ℝ)) / 128 := by
  unfold Machine.quickAtanIndex
  split_ifs with h₁ h₂
  · refine ⟨by norm_num, .inl (by simp [atanPoint]), by simp [atanPoint], by simpa [atanPoint] using da, ?_⟩
    simp only [atanPoint, ↓reduceIte, Rat.cast_zero, sub_zero, mul_zero, add_zero]
    rw [abs_of_nonneg a₀]; exact h₁.le
  · have c : ((atanPoint 449 : ℚ) : ℝ) = 128 := by norm_num [atanPoint, atanPointA, atanPointO]
    rw [c]
    refine ⟨le_rfl, .inr (by norm_num), le_rfl, ?_, ?_⟩
    · obtain ⟨m, e, hm, he, rfl⟩ := da
      have small : (m : ℝ) * 2 ^ e - 128 ≤ m * 2 ^ e := by linarith
      rcases le_or_gt e 7 with e₇ | e₇
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 7 - e := ⟨(7 - e).toNat, by omega⟩
        have p₀ : (0 : ℝ) < 2 ^ e := by positivity
        have e₂ : (m : ℝ) * 2 ^ e - 128 = ((m - 2 ^ k : ℤ) : ℝ) * 2 ^ e := by
          have : (128 : ℝ) = 2 ^ k * 2 ^ e := by rw [← zpow_natCast, hk, ← zpow_add₀ (by norm_num)]; norm_num
          rw [this]; push_cast; ring
        have n₀ : (0 : ℝ) ≤ ((m - 2 ^ k : ℤ) : ℝ) := by
          have : 0 ≤ ((m - 2 ^ k : ℤ) : ℝ) * 2 ^ e := by rw [← e₂]; linarith
          exact nonneg_of_mul_nonneg_left this p₀
        have n₁ : 0 ≤ m - 2 ^ k := by exact_mod_cast n₀
        have : (0 : ℤ) < 2 ^ k := by positivity
        rw [e₂]
        exact ⟨_, e, by rw [abs_of_nonneg n₁]; have := le_abs_self m; omega, he, rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = 7 + k := ⟨(e - 7).toNat, by omega⟩
        have e₂ : (m : ℝ) * 2 ^ (7 + (k : ℤ)) = ((m * 2 ^ k : ℤ) : ℝ) * 128 := by
          rw [zpow_add₀ (by norm_num), zpow_natCast]; push_cast; norm_num; ring
        rw [e₂] at a₁ h₂ ⊢
        have n₁ : ((m * 2 ^ k : ℤ) : ℝ) ≤ 2 ^ 38 := by norm_num at a₁ ⊢; linarith
        have n₂ : (1 : ℝ) ≤ ((m * 2 ^ k : ℤ) : ℝ) := by linarith
        have n₁' : m * 2 ^ k ≤ 2 ^ 38 := by exact_mod_cast n₁
        have n₂' : 1 ≤ m * 2 ^ k := by exact_mod_cast n₂
        refine ⟨m * 2 ^ k - 1, 7, by rw [abs_of_nonneg (by omega)]; omega, by norm_num, ?_⟩
        push_cast; norm_num; ring
    · rw [abs_of_nonneg (by linarith)]; linarith
  · -- in a 32nd of an octave
    push Not at h₁ h₂
    have edge₀ : ((atanEdge 0 : ℚ) : ℝ) ≤ a := by norm_num [atanEdge]; linarith
    set k := Nat.findGreatest (fun k => ((atanEdge k : ℚ) : ℝ) ≤ a) 447 with hk
    have k₁ : k ≤ 447 := Nat.findGreatest_le _
    have lo : ((atanEdge k : ℚ) : ℝ) ≤ a := Nat.findGreatest_spec (P := fun k => ((atanEdge k : ℚ) : ℝ) ≤ a) (Nat.zero_le 447) edge₀
    have hi : a < ((atanEdge (k + 1) : ℚ) : ℝ) := by
      rcases Nat.lt_or_ge k 447 with h | h
      · exact not_le.1 (Nat.findGreatest_is_greatest (P := fun k => ((atanEdge k : ℚ) : ℝ) ≤ a) (Nat.lt_succ_self k) h)
      · have : k = 447 := le_antisymm k₁ h
        rw [this]; norm_num [atanEdge]; exact h₂
    obtain ⟨o, m, m₁, ek⟩ : ∃ o m : ℕ, m < 32 ∧ k = 32 * o + m := ⟨k / 32, k % 32, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 32).symm⟩
    have o₁ : o ≤ 13 := by omega
    set H : ℝ := 2 ^ o / 2 ^ 7 with hH
    have H₀ : 0 < H := by positivity
    have lo' : (1 + m / 32) * H ≤ a := by
      refine le_trans (le_of_eq ?_) lo
      unfold atanEdge
      rw [show k % 32 = m by omega, show k / 32 = o by omega, hH]; push_cast; ring
    have hi' : a < (1 + (m + 1) / 32) * H := by
      refine lt_of_lt_of_eq hi ?_
      unfold atanEdge
      rcases Nat.lt_or_ge m 31 with h | h
      · rw [show (k + 1) % 32 = m + 1 by omega, show (k + 1) / 32 = o by omega, hH]; push_cast; ring
      · have e₁ : m = 31 := by omega
        rw [show (k + 1) % 32 = 0 by omega, show (k + 1) / 32 = o + 1 by omega, hH, e₁, pow_succ]; push_cast; ring
    have c : ((atanPoint (k + 1) : ℚ) : ℝ) = (1 + (2 * m + 1) / 64) * H := by
      unfold atanPoint atanPointA atanPointO
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (k + 1 - 1) % 32 = m by omega,
        show (k + 1 - 1) / 32 = o by omega, hH]
      push_cast; ring
    have m₀ : (0 : ℝ) ≤ m := by positivity
    have m₂ : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
    have mH := mul_nonneg m₀ H₀.le
    have mH' : (m : ℝ) * H ≤ 31 * H := by gcongr
    have cH : H ≤ (1 + (2 * (m : ℝ) + 1) / 64) * H := by nlinarith
    have aH : H ≤ a := by nlinarith
    have d₁ : |a - (1 + (2 * (m : ℝ) + 1) / 64) * H| ≤ H / 64 := by rw [abs_le]; constructor <;> nlinarith
    have H₁ : H ≤ 64 := by
      rw [hH, div_le_iff₀ (by positivity)]
      calc (2 : ℝ) ^ o ≤ 2 ^ 13 := by gcongr; norm_num
        _ = 64 * 2 ^ 7 := by norm_num
    have H₂ : 1 / 128 ≤ H := by
      rw [hH]; have : (1 : ℝ) ≤ 2 ^ o := one_le_pow₀ (by norm_num)
      rw [le_div_iff₀ (by positivity)]; norm_num; linarith
    have dc : IsDouble ((1 + (2 * (m : ℝ) + 1) / 64) * H) := by
      refine ⟨65 + 2 * m, (o : ℤ) - 13, by rw [abs_of_nonneg (by omega)]; omega, by omega, ?_⟩
      rw [hH, zpow_sub₀ (by norm_num), zpow_natCast]; push_cast; norm_num; ring
    rw [c]
    refine ⟨by omega, .inr ?_, by nlinarith, ?_, ?_⟩
    · calc (65 / 8192 : ℝ) = 65 / 64 * (1 / 128) := by norm_num
        _ ≤ 65 / 64 * H := by gcongr
        _ ≤ _ := by nlinarith
    · refine IsDouble.sub_of_le da dc (d₁.trans ?_) (d₁.trans ?_) <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    · refine d₁.trans ?_
      have : H * H ≤ a * ((1 + (2 * (m : ℝ) + 1) / 64) * H) := mul_le_mul aH cH H₀.le (by linarith)
      nlinarith [sq_nonneg (H - 1)]

set_option maxHeartbeats 1000000 in
/-- The tail th·z·P(z) with four terms against th − atan th. -/
theorem quickAtanTail_err (b : Build) {th : ℝ} (h : |th| ≤ 0.007813) :
    |b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1 - (th - arctan th)| ≤ 7.2e-23
      ∧ |b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1| ≤ 1.59e-7 := by
  have U₀ := U_pos; have hη := η_pos
  have hU := U_val
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  have tt : |th * th| ≤ ((tLean ^ 2 : ℚ) : ℝ) := by
    rw [tLean_val, abs_mul, ← sq]; gcongr; norm_num; linarith
  have z₂ : |b.rnd (th * th) - th * th| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * ((tLean ^ 2 : ℚ) : ℝ) := by
    have r := b.rnd_err (th * th)
    have tt' := tt
    rw [tLean_val] at tt' ⊢
    rw [show ((10001 / 10000 * u : ℚ) : ℝ) = 10001 / 10000 * U by rw [Rat.cast_mul, u_cast]; norm_num]
    have : U * |th * th| ≤ U * (7813 / 1000000) ^ 2 := by gcongr
    rw [hU] at *; linarith
  have hR : (0 : ℚ) ≤ tLean ^ 2 := by positivity
  obtain ⟨g₁, g₂⟩ := horner_err b (c := b.leanAtanCoef) (a := leanA) (e := fun k => coefErr (2 * k + 1)) hR
    (by unfold u; norm_num) (fun k => coefErr_nonneg _) tt z₂ 4 1 (fun i hi => leanAtanCoef_err b (by omega))
  have v : (hornerBound leanA (fun k => coefErr (2 * k + 1)) (tLean ^ 2) (10001 / 10000 * u) 4 1).1 ≤ 333347 / 1000000
      ∧ (hornerBound leanA (fun k => coefErr (2 * k + 1)) (tLean ^ 2) (10001 / 10000 * u) 4 1).2 ≤ 666720 / 1000000 * u := by
    decide +kernel
  have w₁ := (Rat.cast_le (K := ℝ)).2 v.1
  have w₂ := (Rat.cast_le (K := ℝ)).2 v.2
  rw [Rat.cast_mul, u_cast] at w₂
  push_cast at w₁ w₂
  set g := b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1
  set G := polyFrom (fun k => ((leanA k : ℚ) : ℝ)) (th * th) 4 1 with hG
  have G₁ : |G| ≤ 0.333347 := (g₁.trans w₁).trans (by norm_num)
  have gG : |g - G| ≤ 0.66672 * U := (g₂.trans w₂).trans (by norm_num)
  have g₃ : |g| ≤ 0.333348 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at gG; linarith
  set zh := b.rnd (th * th)
  have t₀ := abs_nonneg th
  have th2 : |th * th| ≤ 0.000061044 := (abs_mul_le h h).trans (by norm_num)
  have z₃ : |zh - th * th| ≤ U * |th * th| + η := b.rnd_err (th * th)
  have r₁ := b.rnd_err (th * zh)
  set rp := b.rnd (th * zh)
  have T₃ : |th * (th * th)| ≤ 4.7694e-7 := (abs_mul_le h th2).trans (by norm_num)
  have c₁ : |th * zh - th * (th * th)| ≤ 0.007813 * (U * 0.000061044 + η) := by
    rw [← mul_sub]
    exact abs_mul_le h (z₃.trans (by gcongr))
  have c₂ := abs_sub_abs_le_abs_sub (th * zh) (th * (th * th))
  have rp₁ : |rp - th * (th * th)| ≤ 9.5393e-7 * U := by
    have := abs_sub_le rp (th * zh) (th * (th * th))
    have e : η ≤ 1e-20 * U := ηs.trans (by rw [hU]; norm_num)
    rw [hU] at *; linarith
  have S : th * (th * th) * G = th - atanSum 5 th := by
    rw [hG, polyFrom_eq]
    norm_num [atanSum, Finset.sum_range_succ, leanA]; ring
  have tail := abs_arctan_sub_atanSum 5 th
  have tail' : |th| ^ (2 * 5 + 1) / (2 * 5 + 1) ≤ 6.1e-25 := by
    calc |th| ^ (2 * 5 + 1) / (2 * 5 + 1) ≤ (0.007813 : ℝ) ^ (2 * 5 + 1) / (2 * 5 + 1) := by gcongr
      _ ≤ _ := by norm_num
  push_cast at tail
  have rp₂ := abs_sub_abs_le_abs_sub rp (th * (th * th))
  refine ⟨?_, (abs_mul_le (show |rp| ≤ 4.7695e-7 by rw [hU] at rp₁; linarith) g₃).trans (by norm_num)⟩
  have split : rp * g - (th - arctan th) = (rp - th * (th * th)) * g + th * (th * th) * (g - G) + (arctan th - atanSum 5 th) := by
    linear_combination S
  rw [split]
  have m₁ := abs_mul_le rp₁ g₃
  have m₂ := abs_mul_le T₃ gG
  have m₃ := tail.trans tail'
  calc _ ≤ |(rp - th * (th * th)) * g| + |th * (th * th) * (g - G)| + |arctan th - atanSum 5 th| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [hU] at m₁ m₂; linarith

/-! ## The quotient -/

/-- **The quotient**: th and what it leaves times 1/v lie within 10^-30 of u/v, the second part 2.7·10^-18 at most. -/
theorem quickAtanT_err (b : Build) {c a sg : ℝ} (hs : sg = 1 ∨ sg = -1) (hu : IsDouble (a - c)) (c₀ : 0 ≤ c) (c₁ : c ≤ 128)
    (a₀ : 0 ≤ a) (a₁ : a ≤ 2 ^ 45) (hu' : |a - c| ≤ (1 + a * c) / 128) {u vh vl w th R : ℝ} (eu : u = b.rnd (a - c) * sg)
    (evh : vh = b.rnd (a * c + 1)) (evl : vl = b.rnd (a * c + b.rnd (1 - vh))) (ew : w = b.rnd (1 / vh))
    (eth : th = b.rnd (u * w)) (eR : R = b.rnd (-th * vl + b.rnd (-th * vh + u))) :
    |th| ≤ 0.007813 ∧ |R * w| ≤ 2.7e-18 ∧ |w| ≤ 1.0001 ∧ |th + R * w - (a - c) * sg / (1 + a * c)| ≤ 1e-30 := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  obtain ⟨sa, -⟩ := side_cases hs
  set V := 1 + a * c with hV
  have cn : 0 ≤ a * c := by positivity
  have V₁ : 1 ≤ V := by linarith
  have V₀ : 0 < V := by linarith
  have V₂ : V ≤ 2 ^ 52 + 1 := by
    have : a * c ≤ 2 ^ 45 * 128 := mul_le_mul a₁ c₁ c₀ (by positivity)
    rw [hV]; norm_num at this ⊢; linarith
  -- the least double is nothing against v
  have ηb : η ≤ 1e-80 := η_tiny.trans (((pow_le_pow' (by norm_num)).trans tiny670).trans (by norm_num))
  have ηV : η * V ≤ 1e-60 := by
    calc η * V ≤ 1e-80 * (2 ^ 52 + 1) := by gcongr
      _ ≤ _ := by norm_num
  rw [b.rnd_eq hu] at eu
  have u₁ : |u| ≤ 0.0078125 * V := by
    rw [eu, abs_mul, sa, mul_one]; linarith
  -- v in two parts
  have vh₁ := b.rnd_err (a * c + 1)
  rw [show a * c + 1 = V by rw [hV]; ring] at vh₁ evh
  rw [← evh, abs_of_pos V₀] at vh₁
  have vd : IsDouble vh := by rw [evh]; exact b.rnd_double _
  have vh₂ : 1 ≤ vh := by rw [evh, ← b.rnd_eq isDouble_one]; exact b.rnd_mono V₁
  have top : IsDouble (2 ^ 52 + 1 : ℝ) := by
    have := isDouble_int (n := 2 ^ 52 + 1) (by norm_num); push_cast at this; convert this using 1; norm_num
  have vh₃ : vh ≤ 2 ^ 52 + 1 := by rw [evh, ← b.rnd_eq top]; exact b.rnd_mono V₂
  have ex : IsDouble (1 - vh) := by
    -- 1 is a multiple of vh's last place
    obtain ⟨t, t₁, t₂, t₃⟩ := Build.spacing vh (by linarith)
    rw [abs_of_pos (by linarith)] at t₂ t₃
    have t₄ : t ≤ 0 := by
      by_contra hc
      rcases t₃ with h' | h'
      · have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ t := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at this h' vh₃; linarith
      · omega
    have vm : Mult t vh := vd.multiple_of (by
      rw [abs_of_pos (by linarith), zpow_add₀ (by norm_num), mul_comm]
      rcases t₃ with h' | h'
      · exact_mod_cast h'
      · exfalso
        rw [h'] at t₂
        have : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) ≤ 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        linarith)
    have one : Mult t 1 := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -t := ⟨(-t).toNat, by omega⟩
      refine ⟨2 ^ k, ?_⟩
      push_cast
      rw [← zpow_natCast, hk, ← zpow_add₀ (by norm_num)]; norm_num
    refine (one.sub vm).double t₁ ?_
    rw [abs_of_nonpos (by linarith)]; linarith
  rw [b.rnd_eq ex, show a * c + (1 - vh) = V - vh by rw [hV]; ring] at evl
  have vl₁ := b.rnd_err (V - vh)
  rw [← evl, abs_sub_comm V vh] at vl₁
  have vl₂ := abs_sub_abs_le_abs_sub vl (V - vh)
  rw [abs_sub_comm V vh] at vl₂
  have vh₄ : 0 < vh := by linarith
  have ηV' : η ≤ 1e-60 * V := (ηb.trans (by norm_num)).trans (le_mul_of_one_le_right (by norm_num) V₁)
  have vhV := abs_le.1 vh₁
  -- the reciprocal
  have w₁ : |w * V - 1| ≤ 2.0001 * U := by
    have r := b.rnd_err (1 / vh)
    rw [← ew, abs_of_pos (show (0 : ℝ) < 1 / vh by positivity)] at r
    have r' : |(w - 1 / vh) * vh| ≤ U + η * vh := by
      rw [abs_mul, abs_of_pos vh₄]
      calc _ ≤ (U * (1 / vh) + η) * vh := by gcongr
        _ = _ := by field_simp
    have e : w * vh - 1 = (w - 1 / vh) * vh := by field_simp
    have ηvh : η * vh ≤ 1.0001 * 1e-60 := by
      have : η * vh ≤ η * (1.0001 * V) := by gcongr; rw [hU] at vhV; linarith
      linarith
    have k : |w * vh - 1| ≤ 1.00001 * U := by rw [e]; rw [hU] at *; linarith
    have wv := abs_sub_abs_le_abs_sub (w * vh) 1
    rw [abs_one, abs_mul, abs_of_pos vh₄] at wv
    have sp : |w * (V - vh)| ≤ 1.00002 * U := by
      have h₁ : |V - vh| ≤ 1.00001 * U * vh := by
        rw [abs_sub_comm]; rw [hU] at *; linarith
      rw [abs_mul]
      calc _ ≤ |w| * (1.00001 * U * vh) := by gcongr
        _ = 1.00001 * U * (|w| * vh) := by ring
        _ ≤ 1.00001 * U * (1 + 1.00001 * U) := by gcongr; linarith
        _ ≤ _ := by rw [hU]; norm_num
    have e₂ : w * V - 1 = (w * vh - 1) + w * (V - vh) := by ring
    rw [e₂]
    exact (abs_add_le _ _).trans (by linarith)
  have wV := abs_sub_abs_le_abs_sub (w * V) 1
  rw [abs_one] at wV
  have w₂ : |w| * V ≤ 1.0001 := by rw [abs_mul, abs_of_pos V₀] at wV; rw [hU] at *; linarith
  have w₃ : |w| ≤ 1.0001 := (le_mul_of_one_le_right (abs_nonneg w) V₁).trans w₂
  -- th, against V
  have th₁ : |th * V - u| ≤ 3.0002 * U * (0.0078125 * V) + 1e-60 * V := by
    have r := b.rnd_err (u * w)
    rw [← eth] at r
    have e : th * V - u = (th - u * w) * V + u * (w * V - 1) := by ring
    have h₁ : |(th - u * w) * V| ≤ U * |u| * 1.0001 + η * V := by
      rw [abs_mul, abs_of_pos V₀]
      calc _ ≤ (U * |u * w| + η) * V := by gcongr
        _ = U * |u| * (|w| * V) + η * V := by rw [abs_mul]; ring
        _ ≤ _ := by have := mul_le_mul_of_nonneg_left w₂ (mul_nonneg U₀.le (abs_nonneg u)); linarith
    have h₂ : |u * (w * V - 1)| ≤ |u| * (2.0001 * U) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left w₁ (abs_nonneg _)
    have h₃ : η * V ≤ 1e-60 * V := ηV.trans (le_mul_of_one_le_right (by norm_num) V₁)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : U * |u| ≤ U * (0.0078125 * V) := by gcongr
    linarith
  have th₂ : |th * V| ≤ 0.00781261 * V := by have := abs_sub_abs_le_abs_sub (th * V) u; rw [hU] at *; linarith
  have th₃ : |th| ≤ 0.00781261 := by
    rw [abs_mul, abs_of_pos V₀] at th₂; exact le_of_mul_le_mul_right th₂ V₀
  -- what it leaves
  have r₁ := b.rnd_err (-th * vh + u)
  have h₁ : |-th * vh + u| ≤ 0.0313 * U * V := by
    have e : -th * vh + u = -(th * V - u) - th * (vh - V) := by ring
    have : |th * (vh - V)| ≤ 0.00781261 * (U * V + η) := by rw [abs_mul]; gcongr
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_neg]; rw [hU] at *; linarith
  set e₁ := b.rnd (-th * vh + u)
  have vl₃ : |vl| ≤ 1.0001 * U * V := by rw [hU] at *; linarith
  have h₂ : |-th * vl| ≤ 0.00781261 * (1.0001 * U * V) := by rw [abs_mul, abs_neg]; gcongr
  have r₂ := b.rnd_err (-th * vl + e₁)
  rw [← eR] at r₂
  have h₃ := abs_add_le (-th * vl) e₁
  have h₄ := abs_sub_abs_le_abs_sub e₁ (-th * vh + u)
  have h₅ := abs_sub_abs_le_abs_sub R (-th * vl + e₁)
  have h₈ : |th * (vl - (V - vh))| ≤ 0.00781261 * (U * |vh - V| + η) := by rw [abs_mul]; gcongr
  have h₆ : |R| ≤ 0.0235 * U * V := by
    have e : R = (R - (-th * vl + e₁)) + (e₁ - (-th * vh + u)) - (th * V - u) - th * (vl - (V - vh)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [hU] at *; linarith
  have h₇ : |R * w| ≤ 0.0236 * U := by
    rw [abs_mul]
    calc |R| * |w| ≤ 0.0235 * U * V * |w| := by gcongr
      _ = 0.0235 * U * (|w| * V) := by ring
      _ ≤ 0.0235 * U * 1.0001 := by gcongr
      _ ≤ _ := by linarith
  have h₉ : |R * (w * V - 1)| ≤ 0.0235 * U * V * (2.0001 * U) := by rw [abs_mul]; gcongr
  refine ⟨th₃.trans (by norm_num), by rw [hU] at h₇; linarith, w₃, ?_⟩
  rw [← eu]
  have e : (th + R * w - u / V) * V = R * (w * V - 1) + (R - (-th * vl + e₁)) + (e₁ - (-th * vh + u)) - th * (vl - (V - vh)) := by
    field_simp; ring
  have total : |(th + R * w - u / V) * V| ≤ 1e-30 * V := by
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [hU] at *; linarith
  rw [abs_mul, abs_of_pos V₀] at total
  exact le_of_mul_le_mul_right total V₀

/-! ## The angle -/

/-- **The angle**: base + atan(th + e), e the product left to the end, for a base of 0 or past th. -/
theorem quickAngle_err (b : Build) {base : DD ℝ} {B th e : ℝ} (hb : base.Near B (1.61 / 2 ^ 105)) (B₁ : |B| ≤ 1.571)
    (hz : base = ⟨0, 0⟩ ∨ 0.0079 ≤ |B|) (dt : IsDouble th) (t₁ : |th| ≤ 0.007813) (t₂ : |e| ≤ 2.7e-18) {rest : ℝ}
    (er : rest = b.rnd (-b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1
      + b.rnd ((b.fastTwoSum base.hi th).lo + base.lo))) :
    IsDouble (b.fastTwoSum base.hi th).hi ∧ |rest| ≤ 1.5901e-7
      ∧ |(b.fastTwoSum base.hi th).hi + (e + rest) - (B + arctan (th + e))| ≤ 2.6e-22 := by
  have U₀ := U_pos; have hη := η_pos
  have hU := U_val
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  obtain ⟨T₁, T₂⟩ := quickAtanTail_err b t₁
  have shift := arctan_shift (a := th) (e := e) (by linarith) (by linarith)
  have sq₁ : |e| * (|th| + |e|) ^ 2 ≤ 2.7e-18 * 0.0078131 ^ 2 := by
    have := abs_nonneg th; have := abs_nonneg e
    gcongr; linarith
  set rp := b.rnd (th * b.rnd (th * th))
  set g := b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1
  have b₁ : |base.hi| ≤ 1.5711 := (hb.hi_le B₁).trans (by norm_num)
  have b₂ : |base.lo| ≤ 1.5711 * U := hb.ok.small.trans (by rw [mul_comm]; gcongr)
  have lead : Leads base.hi th := by
    rcases hz with e | h
    · exact .inr (.inl (by rw [e]))
    · have := hb.le_hi (L := 0.0079) h
      exact .inl (by norm_num at this ⊢; linarith)
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hb.ok.hi dt lead
  have s₄ := s₁.small
  have s₅ := s₁.hi_le
  rw [s₂] at s₅
  have s₆ := abs_add_le base.hi th
  set s := b.fastTwoSum base.hi th
  have sl : |s.lo| ≤ 1.58 * U := by rw [hU] at *; linarith
  have o₁ := b.rnd_err (s.lo + base.lo)
  have o₂ := abs_add_le s.lo base.lo
  set L := b.rnd (s.lo + base.lo)
  have o₃ := abs_sub_abs_le_abs_sub L (s.lo + base.lo)
  have q₁ := b.rnd_err (-rp * g + L)
  have q₂ := abs_add_le (-rp * g) L
  rw [← er] at q₁
  rw [neg_mul, abs_neg] at q₂
  rw [neg_mul] at q₁
  have q₃ := abs_sub_abs_le_abs_sub rest (-(rp * g) + L)
  refine ⟨s₁.hi, by rw [hU] at *; linarith, ?_⟩
  have split : s.hi + (e + rest) - (B + arctan (th + e)) = (rest - (-(rp * g) + L)) + (L - (s.lo + base.lo))
      - (rp * g - (th - arctan th)) + (base.val - B) - (arctan (th + e) - arctan th - e) := by
    unfold DD.val at *; linear_combination s₂
  rw [split]
  have tri : ∀ c₁ c₂ c₃ c₄ c₅ : ℝ, |c₁ + c₂ - c₃ + c₄ - c₅| ≤ |c₁| + |c₂| + |c₃| + |c₄| + |c₅| :=
    fun c₁ c₂ c₃ c₄ c₅ => by
      rw [abs_le]
      constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄, le_abs_self c₅,
        neg_le_abs c₁, neg_le_abs c₂, neg_le_abs c₃, neg_le_abs c₄, neg_le_abs c₅]
  refine (tri _ _ _ _ _).trans ?_
  have h₁ : |base.val - B| ≤ 1e-31 := hb.err.trans (by norm_num)
  rw [hU] at *; norm_num at sq₁ shift ⊢; linarith

/-! ## The kernel -/

/-- atan of a = |x| as the angle of c and of the quotient. -/
theorem arctan_point {a c : ℝ} (a₀ : 0 ≤ a) (c₀ : 0 ≤ c) : arctan a = arctan c + arctan ((a - c) / (1 + a * c)) := by
  have V₀ : 0 < 1 + a * c := by positivity
  have h := arctan_add (x := c) (y := (a - c) / (1 + a * c)) (by
    rw [← mul_div_assoc, div_lt_one V₀]; nlinarith [mul_nonneg c₀ c₀])
  rw [h]; congr 1
  have w : (1 : ℝ) - c * ((a - c) / (1 + a * c)) = (1 + c * c) / (1 + a * c) := by field_simp; ring
  have w' : c + (a - c) / (1 + a * c) = (1 + c * c) * a / (1 + a * c) := by field_simp; ring
  have p : 0 < 1 + c * c := by positivity
  rw [w, w']; field_simp

theorem quickAtanTable_zero (b : Build) : b.quickAtanTable 0 = ⟨0, 0⟩ := by
  unfold Machine.quickAtanTable
  rw [show quickAtanFixed 0 = 0 from rfl]
  simp [Machine.ofFixed, Machine.fastTwoSum, b.rnd_zero]

/-- Every point but 0 has an angle past the largest quotient. -/
theorem arctan_point_ge {c : ℝ} (h : 65 / 8192 ≤ c) : 0.0079 ≤ arctan c := by
  refine le_trans ?_ (arctan_le_arctan_iff.2 h)
  have s := abs_arctan_sub_atanSum 1 (65 / 8192)
  have e : atanSum 1 (65 / 8192 : ℝ) = 65 / 8192 := by simp [atanSum]
  rw [e] at s
  have := (abs_le.1 s).1
  norm_num at this ⊢; linarith

/-- **The quick kernel in parts**, in every build: doubles, and the sum's error with the roundings at the size of the rest, as
`parts_answer` asks for them. -/
theorem quickAtanParts_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 45) :
    let v := b.quickAtanParts x
    IsDouble v.p ∧ IsDouble v.a ∧ IsDouble v.r ∧ |v.e| ≤ 2 ∧ |v.a * v.e + v.r| ≤ 1.5902e-7
      ∧ |v.p + (v.a * v.e + v.r) - arctan x| + U * (|v.r| + |v.a * v.e + v.r|) ≤ 3.1e-22 := by
  have hU := U_val
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := quickAtanIndex_near hx.abs (abs_nonneg x) hx'
  intro v
  have a₀ := abs_nonneg x
  have tab := quickAtanTable_near b i₁
  have zero : Machine.quickAtanIndex |x| = 0 → b.quickAtanTable (Machine.quickAtanIndex |x|) = ⟨0, 0⟩ := fun h => by
    rw [h]; exact quickAtanTable_zero b
  have pos : Machine.quickAtanIndex |x| ≠ 0 → 65 / 8192 ≤ ((atanPoint (Machine.quickAtanIndex |x|) : ℚ) : ℝ) := fun h => by
    rcases i₂ with k | k
    · exfalso
      unfold atanPoint at k
      rw [ite_eq_right h] at k
      have := (atanPointA_le (Machine.quickAtanIndex |x|)).1
      have p : (0 : ℚ) < atanPointA (Machine.quickAtanIndex |x|) * 2 ^ atanPointO (Machine.quickAtanIndex |x|) / 2 ^ 13 := by
        have : (0 : ℚ) < atanPointA (Machine.quickAtanIndex |x|) := by exact_mod_cast (by omega)
        positivity
      have p' : ((atanPointA (Machine.quickAtanIndex |x|) * 2 ^ atanPointO (Machine.quickAtanIndex |x|) / 2 ^ 13 : ℚ) : ℝ) ≠ 0 := by
        exact_mod_cast p.ne'
      exact p' k
    · exact k
  have c₀ : 0 ≤ ((atanPoint (Machine.quickAtanIndex |x|) : ℚ) : ℝ) := by rcases i₂ with k | k <;> linarith
  set sg : ℝ := if x < 0 then -1 else 1 with hsg
  have hs : sg = 1 ∨ sg = -1 := by rw [hsg]; split_ifs <;> simp
  have ev : v = b.quickAtanAt ((atanPoint (Machine.quickAtanIndex |x|) : ℚ) : ℝ) (b.quickAtanTable (Machine.quickAtanIndex |x|)) |x| sg := rfl
  set c := ((atanPoint (Machine.quickAtanIndex |x|) : ℚ) : ℝ)
  set t := b.quickAtanTable (Machine.quickAtanIndex |x|)
  have xa : arctan x = sg * arctan |x| := by
    rw [hsg]; split_ifs with h
    · rw [abs_of_neg h, arctan_neg]; ring
    · rw [abs_of_nonneg (not_lt.1 h), one_mul]
  -- the table's part with the sign
  have base : (⟨t.hi * sg, t.lo * sg⟩ : DD ℝ).Near (sg * arctan c) (1.61 / 2 ^ 105) := by
    rcases hs with h | h <;> rw [h]
    · simpa using tab
    · have := tab.neg; unfold Machine.ddNeg at this; simpa using this
  obtain ⟨sa, -⟩ := side_cases hs
  have cb : 0 ≤ arctan c := arctan_nonneg.2 c₀
  have cb' : arctan c < 1.571 := (arctan_lt_pi_div_two c).trans (by linarith [pi_lt_d4])
  have big : (⟨t.hi * sg, t.lo * sg⟩ : DD ℝ) = ⟨0, 0⟩ ∨ 0.0079 ≤ |sg * arctan c| := by
    by_cases h : Machine.quickAtanIndex |x| = 0
    · left; rw [zero h]; simp
    · right; rw [abs_mul, sa, one_mul, abs_of_nonneg cb]; exact arctan_point_ge (pos h)
  obtain ⟨t₁, t₂, t₃, t₄⟩ := quickAtanT_err b hs i₄ c₀ i₃ a₀ hx' i₅ rfl rfl rfl rfl rfl rfl
  obtain ⟨o₁, o₂, o₃⟩ := quickAngle_err b base (by rw [abs_mul, sa, one_mul, abs_of_nonneg cb]; exact cb'.le) big (b.rnd_double _)
    t₁ t₂ rfl
  have move := arctan_lip (v.e) (v.e)
  rw [ev]
  unfold Machine.quickAtanAt
  dsimp only at t₁ t₂ t₃ t₄ o₁ o₂ o₃ ⊢
  set u := b.rnd (|x| - c) * sg
  set vh := b.rnd (|x| * c + 1)
  set vl := b.rnd (|x| * c + b.rnd (1 - vh))
  set w := b.rnd (1 / vh)
  set th := b.rnd (u * w)
  set R := b.rnd (-th * vl + b.rnd (-th * vh + u))
  set rest := b.rnd (-b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1
      + b.rnd ((b.fastTwoSum (t.hi * sg) th).lo + t.lo * sg))
  have low := abs_add_le (R * w) rest
  refine ⟨o₁, b.rnd_double _, b.rnd_double _, by linarith, by linarith, ?_⟩
  have angle : arctan x = sg * arctan c + arctan ((|x| - c) * sg / (1 + |x| * c)) := by
    rw [xa, arctan_point a₀ c₀]
    rcases hs with h | h <;> rw [h]
    · simp
    · rw [mul_neg_one, neg_div, arctan_neg]; ring
  have near := (arctan_lip (th + R * w) ((|x| - c) * sg / (1 + |x| * c))).trans t₄
  have := abs_add_le ((b.fastTwoSum (t.hi * sg) th).hi + (R * w + rest) - (sg * arctan c + arctan (th + R * w)))
    (arctan (th + R * w) - arctan ((|x| - c) * sg / (1 + |x| * c)))
  rw [show (b.fastTwoSum (t.hi * sg) th).hi + (R * w + rest) - (sg * arctan c + arctan (th + R * w))
    + (arctan (th + R * w) - arctan ((|x| - c) * sg / (1 + |x| * c)))
    = (b.fastTwoSum (t.hi * sg) th).hi + (R * w + rest) - arctan x by rw [angle]; ring] at this
  rw [hU]; linarith

/-- **The quick kernel as a pair**, in every build: two doubles, the second one small, and their sum's error. -/
theorem quickAtan_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 45) :
    IsDouble (b.quickAtan x).hi ∧ IsDouble (b.quickAtan x).lo ∧ |(b.quickAtan x).lo| ≤ 1.6e-7
      ∧ |(b.quickAtan x).val - arctan x| ≤ 3.2e-22 := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  obtain ⟨h₁, -, -, -, h₂, h₃⟩ := quickAtanParts_err b hx hx'
  have r := b.rnd_err ((b.quickAtanParts x).a * (b.quickAtanParts x).e + (b.quickAtanParts x).r)
  refine ⟨h₁, b.rnd_double _, ?_, ?_⟩
  all_goals
    unfold Machine.quickAtan
    dsimp only
    set v := b.quickAtanParts x
    set L := b.rnd (v.a * v.e + v.r)
  · have := abs_sub_abs_le_abs_sub L (v.a * v.e + v.r)
    rw [hU] at *; norm_num at ηs; linarith
  · change |v.p + L - arctan x| ≤ _
    have := abs_add_le (v.p + (v.a * v.e + v.r) - arctan x) (L - (v.a * v.e + v.r))
    rw [show v.p + (v.a * v.e + v.r) - arctan x + (L - (v.a * v.e + v.r)) = v.p + L - arctan x by ring] at this
    have n := abs_nonneg v.r
    rw [hU] at *; norm_num at ηs; linarith

end Libq
