module

public import Libq.CbrtSeries
public import Libq.CbrtDouble
public import Libq.DDTables

/-!
# cbrt on the double-double tier

`lean::cbrt_value` (include/q/math/detail/dd.hpp): x = 2^(3q + r)·f with f in [1, 2), a table's point c near 1/f and its
∛(1/c), and the series of ∛(1 + u) at u = f·c − 1; and `full::cbrt_value`, one Newton step from it.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `cbrt_num`: the table's point over 2^11. -/
def cbrtNum (i : ℕ) : ℕ := (2 ^ 20 / (257 + 2 * i) + 1) / 2

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] [FloorRing α] (b : Machine α)

/-- `cbrt_of`: ∛(n/d) as a table entry. -/
def cbrtOf (n d : ℕ) : DD α := b.ofFixed (iroot 3 (n * 2 ^ (3 * 136) / d) : ℤ) 136
/-- `Cbrt` and `Cbrt2`. -/
def cbrtTable (i : ℕ) : DD α := b.cbrtOf (2 ^ 11) (cbrtNum i)
def cbrtTable2 (r : ℤ) : DD α := if r = 0 then ⟨1, 0⟩ else if r = 1 then b.cbrtOf 2 1 else b.cbrtOf 4 1
def cbrtCoef (k : ℕ) : α := b.rnd ((cbrtQ.getD k 0 : ℚ) : α)

/-- The sum of the kernel, from the table's product `t`, the scaled argument `f` and its sign's point `c`. -/
def leanCbrtCore (t f : DD α) (c : α) : DD α :=
  let p := b.twoProd f.hi c
  let uh := b.rnd (p.hi - 1)
  let ul := b.rnd (f.lo * c + p.lo)
  let q := b.horner b.cbrtCoef uh 7 0
  let th := b.twoProd uh (thirdHi : α)
  let w := b.rnd (b.rnd (uh * uh) * q
    + b.rnd (ul * b.rnd (2 * uh * q + (thirdHi : α)) + b.rnd (uh * (thirdLo : α) + th.lo)))
  let h := b.twoProd t.hi th.hi
  let s := b.fastTwoSum t.hi h.hi
  b.fastTwoSum s.hi (b.rnd (s.lo + b.rnd (h.lo + b.rnd (t.lo + b.rnd (t.hi * w + b.rnd (t.lo * th.hi))))))

/-- `lean::cbrt_value`. -/
def leanCbrt (x : DD α) : DD α :=
  if x.hi = 0 then ⟨0, 0⟩
  else
    let e := Int.log 2 |x.hi|
    let σ : α := if x.hi < 0 then -1 else 1
    let f := b.ddScale x (-e)
    let i := ⌊(|f.hi| - 1) * 128⌋.toNat
    let t := b.ddMul (b.cbrtTable i) (b.cbrtTable2 (e % 3))
    let v := b.ddScale (b.leanCbrtCore t f ((cbrtNum i : α) / 2 ^ 11 * σ)) (e / 3)
    ⟨v.hi * σ, v.lo * σ⟩

/-- `full::cbrt_value`. -/
def fullCbrt (x : DD α) : DD α :=
  if x.hi = 0 then ⟨0, 0⟩
  else
    let y := (b.leanCbrt x).hi
    let e := b.ddAdd (b.ddMulOne (b.twoProd y y) y) (ddNeg x)
    b.fastTwoSum y (b.rnd (-e.hi / b.rnd (b.rnd (3 * y) * y)))
end Machine

/-! ## The table -/

set_option exponentiation.threshold 500 in
theorem cbrtOf_near (b : Build) {n d : ℕ} (hd : 0 < d) (h : d ≤ n) :
    (b.cbrtOf n d).Ok ∧ |(b.cbrtOf n d).val - cbrt (n / d)| ≤ 2.02 * (U * U) * cbrt (n / d) ∧ 1 ≤ cbrt (n / d) := by
  have hU := U_val
  have d₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have one : (1 : ℝ) ≤ n / d := by rw [le_div_iff₀ d₀, one_mul]; exact_mod_cast h
  have t₁ : 1 ≤ cbrt (n / d) := cube_le (by rw [cbrt_cube]; simpa using one)
  obtain ⟨r₁, r₂⟩ := iroot_spec (.inr rfl) (n * 2 ^ (3 * 136) / d)
  set r := iroot 3 (n * 2 ^ (3 * 136) / d)
  obtain ⟨o, e⟩ := ofFixed_err b (r : ℤ) (S := 136) (by norm_num)
  change (b.cbrtOf n d).Ok at o
  change |(b.cbrtOf n d).val - _| ≤ _ at e
  refine ⟨o, ?_, t₁⟩
  set t := cbrt (n / d)
  have tt : t ^ 3 = n / d := cbrt_cube _
  set P : ℝ := 2 ^ 136 with hP
  have P₀ : 0 < P := by positivity
  have PP : ((2 ^ (3 * 136) : ℕ) : ℝ) = P ^ 3 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm 3 136, pow_mul]
  -- the integer root is the floor of t·2^136
  have l₁ : (r : ℝ) ≤ t * P := by
    refine cube_le ?_
    have a : r ^ 3 * d ≤ n * 2 ^ (3 * 136) := (Nat.mul_le_mul_right d r₁).trans (Nat.div_mul_le_self _ _)
    have a' : (r : ℝ) ^ 3 * d ≤ n * P ^ 3 := by rw [← PP]; exact_mod_cast a
    rw [mul_pow, tt, div_mul_eq_mul_div, le_div_iff₀ d₀]; exact a'
  have l₂ : t * P ≤ r + 1 := by
    refine (cube_lt ?_).le
    have a : n * 2 ^ (3 * 136) < (r + 1) ^ 3 * d := by
      rw [Nat.div_lt_iff_lt_mul hd] at r₂; exact r₂
    have a' : (n : ℝ) * P ^ 3 < ((r : ℝ) + 1) ^ 3 * d := by rw [← PP]; exact_mod_cast a
    rw [mul_pow, tt, div_mul_eq_mul_div, div_lt_iff₀ d₀]; exact a'
  have y : |(((r : ℕ) : ℤ) : ℝ) / P - t| ≤ 1 / P := by
    have : (((r : ℕ) : ℤ) : ℝ) / P - t = (r - t * P) / P := by rw [Int.cast_natCast]; field_simp
    rw [this, abs_div, abs_of_pos P₀]
    gcongr; rw [abs_le]; constructor <;> linarith
  have a := abs_sub_abs_le_abs_sub ((((r : ℕ) : ℤ) : ℝ) / P) t
  rw [abs_of_pos (by linarith : 0 < t)] at a
  have Pv : 1 / P = 1 / 2 ^ 136 := rfl
  rw [Pv] at y
  calc |(b.cbrtOf n d).val - t| = |((b.cbrtOf n d).val - (((r : ℕ) : ℤ) : ℝ) / P) + ((((r : ℕ) : ℤ) : ℝ) / P - t)| := by
        congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by rw [UU_val]; norm_num at *; linarith

/-- The table's point: |f·c − 1| stays within `cbrtR` for f in its step. -/
theorem cbrtNum_facts : ∀ i < 128, 1025 ≤ cbrtNum i ∧ cbrtNum i ≤ 2048 ∧ (1 - 405 / 100000 : ℚ) ≤ (1 + i / 128) * (cbrtNum i / 2 ^ 11)
    ∧ (1 + (i + 1) / 128) * (cbrtNum i / 2 ^ 11) ≤ (1 + 405 / 100000 : ℚ) := by
  decide +kernel

theorem cbrt_mul (a c : ℝ) : cbrt (a * c) = cbrt a * cbrt c := cbrt_eq (by rw [mul_pow, cbrt_cube, cbrt_cube])
theorem cbrt_mono {a c : ℝ} (h : a ≤ c) : cbrt a ≤ cbrt c := cube_le (by rw [cbrt_cube, cbrt_cube]; exact h)
theorem cbrt_one : cbrt 1 = 1 := cbrt_eq (by norm_num)

/-- The table's product: ∛(2^r/c). -/
theorem cbrtTables_near (b : Build) {i : ℕ} (hi : i < 128) {r : ℤ} (hr : r = 0 ∨ r = 1 ∨ r = 2) :
    let τ := cbrt (2 ^ r * (2 ^ 11 / cbrtNum i))
    let t := b.ddMul (b.cbrtTable i) (b.cbrtTable2 r)
    t.Ok ∧ |t.val - τ| ≤ 12.2 * (U * U) * τ ∧ 1 ≤ τ ∧ τ ≤ 2.01 := by
  intro τ t
  have hU := U_val
  have hη := η_le_200
  obtain ⟨n₁, n₂, -, -⟩ := cbrtNum_facts i hi
  have N₁ : (1025 : ℝ) ≤ cbrtNum i := by exact_mod_cast n₁
  have N₂ : (cbrtNum i : ℝ) ≤ 2048 := by exact_mod_cast n₂
  obtain ⟨o₁, e₁, g₁⟩ := cbrtOf_near b (n := 2 ^ 11) (d := cbrtNum i) (by omega) (by omega)
  change (b.cbrtTable i).Ok at o₁
  change |(b.cbrtTable i).val - _| ≤ _ at e₁
  push_cast at e₁ g₁
  norm_num at e₁ g₁
  set γ := cbrt (2048 / (cbrtNum i : ℝ))
  have γ₂ : γ ≤ 1.2597 := cube_le (by
    rw [cbrt_cube, div_le_iff₀ (by linarith)]; norm_num; linarith)
  -- ∛(2^r), exact for r = 0
  have two : (b.cbrtTable2 r).Ok ∧ |(b.cbrtTable2 r).val - cbrt (2 ^ r)| ≤ 2.02 * (U * U) * cbrt (2 ^ r) ∧ 1 ≤ cbrt (2 ^ r)
      ∧ cbrt ((2 : ℝ) ^ r) ≤ 1.5875 := by
    unfold Machine.cbrtTable2
    rcases hr with rfl | rfl | rfl
    · simp only [ite_true, zpow_zero, cbrt_one]
      refine ⟨⟨by simpa using isDouble_int (n := 1) (by norm_num), isDouble_zero, by simp [U_pos.le]⟩, ?_, le_rfl, by norm_num⟩
      simp [DD.val]; positivity
    · have h := cbrtOf_near b (n := 2) (d := 1) (by norm_num) (by norm_num)
      simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
      norm_num
      exact ⟨h.1, h.2.1.trans (by norm_num), h.2.2, cube_le (by rw [cbrt_cube]; norm_num)⟩
    · have h := cbrtOf_near b (n := 4) (d := 1) (by norm_num) (by norm_num)
      simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
      norm_num
      exact ⟨h.1, h.2.1.trans (by norm_num), h.2.2, cube_le (by rw [cbrt_cube]; norm_num)⟩
  obtain ⟨o₂, e₂, δ₁, δ₂⟩ := two
  set δ := cbrt ((2 : ℝ) ^ r)
  have τe : τ = δ * γ := by
    change cbrt (2 ^ r * (2 ^ 11 / cbrtNum i)) = _; rw [cbrt_mul]; norm_num; rfl
  have τ₁ : 1 ≤ τ := by rw [τe]; nlinarith
  have τ₂ : τ ≤ 2.01 := by rw [τe]; nlinarith
  obtain ⟨o, m⟩ := b.ddMul_err o₁ o₂
  refine ⟨o, ?_, τ₁, τ₂⟩
  set A := b.cbrtTable i
  set B := b.cbrtTable2 r
  replace e₁ : |A.val - γ| ≤ 2.02 * (U * U) * γ := e₁.trans (le_of_eq (by norm_num))
  have a₁ := abs_le.1 e₁
  have a₂ := abs_le.1 e₂
  have γ₀ : 0 < γ := by linarith
  have δ₀ : 0 < δ := by linarith
  have A₁ : |A.val| ≤ 1.0000001 * γ := by rw [hU] at a₁; rw [abs_le]; constructor <;> linarith [a₁.1, a₁.2]
  have B₁ : |B.val| ≤ 1.0000001 * δ := by rw [hU] at a₂; rw [abs_le]; constructor <;> linarith [a₂.1, a₂.2]
  have A₂ : |A.hi| ≤ 1.0000002 * γ := by have := o₁.hi_le; rw [hU] at this; linarith
  have B₂ : |B.hi| ≤ 1.0000002 * δ := by have := o₂.hi_le; rw [hU] at this; linarith
  have AB : |A.hi| * |B.hi| ≤ 1.0000005 * (δ * γ) := by
    calc _ ≤ (1.0000002 * γ) * (1.0000002 * δ) := by gcongr
      _ = 1.00000040000004 * (δ * γ) := by ring
      _ ≤ _ := by gcongr; norm_num
  have e : t.val - τ = (t.val - A.val * B.val) + (A.val - γ) * B.val + γ * (B.val - δ) := by rw [τe]; ring
  have p₁ : |(A.val - γ) * B.val| ≤ 2.02 * (U * U) * γ * (1.0000001 * δ) := by rw [abs_mul]; gcongr
  have p₂ : |γ * (B.val - δ)| ≤ γ * (2.02 * (U * U) * δ) := by rw [abs_mul, abs_of_pos γ₀]; gcongr
  have UU : 0 ≤ U * U := mul_self_nonneg U
  have m' : |t.val - A.val * B.val| ≤ 8.02 * (U * U) * (1.0000005 * (δ * γ)) + 8 * η := m.trans (by gcongr)
  have dg : 1 ≤ δ * γ := by rw [← τe]; exact τ₁
  rw [e, τe]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have q₁ : 0 < U * U * (δ * γ) := by have := U_pos; positivity
  have q₂ : 8 * η ≤ 0.001 * (U * U * (δ * γ)) := by
    have : U * U * 1 ≤ U * U * (δ * γ) := by gcongr
    rw [UU_val] at this ⊢; norm_num at hη this ⊢; linarith
  linarith

/-! ## The sum -/

theorem cbrtHorner_facts : (hornerBound (cbrtQ.getD · 0) (fun _ => 1001 / 1000 * u) cbrtR 0 7 0).2 ≤ 23 / 100 * u := by
  decide +kernel

theorem cbrtQ_big : ∀ k < 7, 1 / 100 ≤ |cbrtQ.getD k 0| ∧ |cbrtQ.getD k 0| ≤ 1 := by decide +kernel

theorem cbrtCoef_err (b : Build) {k : ℕ} (hk : k < 7) :
    |b.cbrtCoef k - ((cbrtQ.getD k 0 : ℚ) : ℝ)| ≤ ((1001 / 1000 * u : ℚ) : ℝ) * |((cbrtQ.getD k 0 : ℚ) : ℝ)| := by
  have h := b.rnd_err ((cbrtQ.getD k 0 : ℚ) : ℝ)
  have c : ((1 / 100 : ℚ) : ℝ) ≤ |((cbrtQ.getD k 0 : ℚ) : ℝ)| := by exact_mod_cast (cbrtQ_big k hk).1
  have hη := η_le_200
  push_cast at c ⊢
  rw [u_cast]
  refine h.trans ?_
  generalize |((cbrtQ.getD k 0 : ℚ) : ℝ)| = q at *
  rw [U_val]; norm_num at hη c ⊢; linarith

/-- The polynomial as the code has it, at an argument within the range. -/
theorem cbrtHorner_err (b : Build) {v : ℝ} (hv : |v| ≤ 416 / 100000) :
    |b.horner b.cbrtCoef v 7 0 - evalP cbrtQ v| ≤ 23 / 100 * U := by
  obtain ⟨-, h⟩ := horner_err b (c := b.cbrtCoef) (a := (cbrtQ.getD · 0)) (e := fun _ => 1001 / 1000 * u) (Z := cbrtR) (Dz := 0)
    (by unfold cbrtR; norm_num) le_rfl (fun _ => by unfold u; norm_num) (z := v) (z' := v) (by rw [cbrtR_val]; exact hv)
    (by simp) 7 0 (fun i hi => by rw [zero_add]; exact cbrtCoef_err b hi)
  have e := polyFrom_getD cbrtQ v 0
  have c : ((( hornerBound (cbrtQ.getD · 0) (fun _ => 1001 / 1000 * u) cbrtR 0 7 0).2 : ℚ) : ℝ) ≤ ((23 / 100 * u : ℚ) : ℝ) := by
    exact_mod_cast cbrtHorner_facts
  push_cast at c; rw [u_cast] at c
  have e' : polyFrom (fun k => ((cbrtQ.getD k 0 : ℚ) : ℝ)) v 7 0 = evalP cbrtQ v := e
  rw [e'] at h
  exact h.trans c

/-- `w` of the kernel: what ∛(1 + u) − 1 has past the high part of uh/3. -/
def Machine.cbrtTail {α : Type} [Field α] (b : Machine α) (uh ul q : α) (th : DD α) : α :=
  b.rnd (b.rnd (uh * uh) * q + b.rnd (ul * b.rnd (2 * uh * q + (thirdHi : α)) + b.rnd (uh * (thirdLo : α) + th.lo)))

set_option maxHeartbeats 1000000 in
/-- The tail against the series' eight terms, for u = uh + δ: within 1.01·10^-5 of U. -/
theorem cbrtTail_err (b : Build) {uh ul δ q : ℝ} (du : IsDouble uh) (u₁ : |uh| ≤ 0.0041501) (δ₁ : |δ| ≤ 2.02 * U)
    (l₁ : |ul - δ| ≤ 2.03 * (U * U)) (q₁ : |q - evalP cbrtQ uh| ≤ 23 / 100 * U) :
    |b.cbrtTail uh ul q (b.twoProd uh ((thirdHi : ℚ) : ℝ))
        - ((uh + δ) / 3 + (uh + δ) ^ 2 * evalP cbrtQ (uh + δ) - (b.twoProd uh ((thirdHi : ℚ) : ℝ)).hi)| ≤ 1.01e-5 * U
      ∧ |b.cbrtTail uh ul q (b.twoProd uh ((thirdHi : ℚ) : ℝ))| ≤ 1.93e-6
      ∧ |(b.twoProd uh ((thirdHi : ℚ) : ℝ)).hi| ≤ 0.00139 := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  have ηs : η ≤ 1e-9 * (U * U) := by have := η_le_200; rw [UU_val]; norm_num at this ⊢; linarith
  have Uv : U ≤ 1.2e-16 := by rw [hU]; norm_num
  have UU : U * U ≤ 1.2e-16 * U := by gcongr
  have UU₀ : 0 ≤ U * U := mul_self_nonneg U
  obtain ⟨t₁, t₂⟩ := third_facts
  have dt : IsDouble ((thirdHi : ℚ) : ℝ) := by
    rw [t₁, show (6004799503160661 : ℝ) / 18014398509481984 = ((6004799503160661 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) by norm_num]
    exact isDouble_of_le (by norm_num) (by norm_num)
  obtain ⟨-, -, h₁, h₂, h₃⟩ := b.twoProd_spec du dt
  have v₁ : |uh + δ| ≤ 416 / 100000 := (abs_add_le _ _).trans (by linarith)
  have uq := cbrtQ_abs (u := uh) (u₁.trans (by norm_num))
  have vq := cbrtQ_abs v₁
  have mq := cbrtQ_move (u := uh) (v := uh + δ) (u₁.trans (by norm_num)) v₁
  rw [show uh - (uh + δ) = -δ by ring, abs_neg] at mq
  unfold Machine.cbrtTail
  change |(b.twoProd uh ((thirdHi : ℚ) : ℝ)).hi + (b.twoProd uh ((thirdHi : ℚ) : ℝ)).lo - _| ≤ _ at h₁
  set th := b.twoProd uh ((thirdHi : ℚ) : ℝ)
  rw [t₁] at *
  rw [t₂]
  set Q := evalP cbrtQ uh
  set Q' := evalP cbrtQ (uh + δ)
  have uθ : |uh * (6004799503160661 / 18014398509481984)| ≤ 0.0013834 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 18014398509481984)]; linarith
  have uθ' : |uh * (6004799503160661 / 324518553658426726783156020576256)| ≤ 0.00070 * U := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 324518553658426726783156020576256), hU]
    norm_num at u₁ ⊢; linarith
  have tri : ∀ x y : ℝ, |x| ≤ |y| + |x - y| := fun x y => by
    calc |x| = |y + (x - y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have st : ∀ {x y c : ℝ}, |x - y| ≤ U * |y| + η → |y| ≤ c → |x| ≤ c + (U * c + η) ∧ |x - y| ≤ U * c + η := fun {x y c} h hc => by
    have : U * |y| ≤ U * c := by gcongr
    have := tri x y
    constructor <;> linarith
  -- each step's value and rounding
  have uu : |uh * uh| ≤ 1.72234e-5 := by
    rw [abs_mul]; calc _ ≤ (0.0041501 : ℝ) * 0.0041501 := by gcongr
                     _ ≤ _ := by norm_num
  have e₁ := b.rnd_err (uh * uh)
  set z := b.rnd (uh * uh)
  have q₂ : |q| ≤ 0.1115 := (tri q Q).trans (by linarith)
  have zq : |z * q| ≤ 1.9205e-6 := by
    rw [abs_mul]
    have : |z| ≤ 1.72235e-5 := (st e₁ uu).1.trans (by linarith)
    calc _ ≤ (1.72235e-5 : ℝ) * 0.1115 := by gcongr
      _ ≤ _ := by norm_num
  have uq₂ : |2 * uh * q| ≤ 0.00093 := by
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * (0.0041501 : ℝ) * 0.1115 := by gcongr
      _ ≤ _ := by norm_num
  have e₂ := b.rnd_err (2 * uh * q + 6004799503160661 / 18014398509481984)
  have a₂ : |2 * uh * q + 6004799503160661 / 18014398509481984| ≤ 0.33428 :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 18014398509481984)]; linarith)
  set s₁ := b.rnd (2 * uh * q + 6004799503160661 / 18014398509481984)
  have e₃ := b.rnd_err (uh * (6004799503160661 / 324518553658426726783156020576256) + th.lo)
  have a₃ : |uh * (6004799503160661 / 324518553658426726783156020576256) + th.lo| ≤ 0.0021 * U :=
    (abs_add_le _ _).trans (by
      rw [abs_mul uh (6004799503160661 / 18014398509481984)] at uθ h₃
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 18014398509481984)] at uθ h₃
      have : U * (|uh| * (6004799503160661 / 18014398509481984)) ≤ U * 0.0013834 := by gcongr
      linarith)
  set s₂ := b.rnd (uh * (6004799503160661 / 324518553658426726783156020576256) + th.lo)
  have s₁' : |s₁| ≤ 0.33429 := (st e₂ a₂).1.trans (by linarith)
  have s₂' : |s₂| ≤ 0.00211 * U := (st e₃ a₃).1.trans (by linarith)
  have ul' : |ul| ≤ 2.0201 * U := (tri ul δ).trans (by linarith)
  have us : |ul * s₁| ≤ 0.6754 * U := by
    rw [abs_mul]; calc _ ≤ 2.0201 * U * 0.33429 := by gcongr
                     _ ≤ _ := by linarith
  have e₄ := b.rnd_err (ul * s₁ + s₂)
  have a₄ : |ul * s₁ + s₂| ≤ 0.6776 * U := (abs_add_le _ _).trans (by linarith)
  set i := b.rnd (ul * s₁ + s₂)
  have i' : |i| ≤ 0.678 * U := (st e₄ a₄).1.trans (by linarith)
  have e₅ := b.rnd_err (z * q + i)
  have a₅ : |z * q + i| ≤ 1.9206e-6 := (abs_add_le _ _).trans (by linarith)
  set w := b.rnd (z * q + i)
  have w' : |w| ≤ 1.93e-6 := (st e₅ a₅).1.trans (by linarith)
  have th' : |th.hi| ≤ 0.00139 := (st h₂ uθ).1.trans (by linarith)
  refine ⟨?_, w', th'⟩
  -- the pieces of the difference
  have k₁ : |(z - uh * uh) * q| ≤ 1.93e-6 * U := by
    rw [abs_mul]
    have : |z - uh * uh| ≤ 1.7224e-5 * U := (st e₁ uu).2.trans (by linarith)
    calc _ ≤ 1.7224e-5 * U * 0.1115 := by gcongr
      _ ≤ _ := by linarith
  have k₂ : |uh * uh * (q - Q)| ≤ 3.97e-6 * U := by
    rw [abs_mul]; calc _ ≤ (1.72234e-5 : ℝ) * (23 / 100 * U) := by gcongr
                     _ ≤ _ := by linarith
  have k₃ : |ul * (s₁ - (2 * uh * q + 6004799503160661 / 18014398509481984))| ≤ 0.68 * (U * U) := by
    rw [abs_mul]
    have : |s₁ - (2 * uh * q + 6004799503160661 / 18014398509481984)| ≤ 0.3343 * U :=
      (st e₂ a₂).2.trans (by linarith)
    calc _ ≤ 2.0201 * U * (0.3343 * U) := by gcongr
      _ = 0.67531943 * (U * U) := by ring
      _ ≤ _ := by have : 0 ≤ U * U := mul_self_nonneg U
                  linarith
  have k₄ : |(ul - δ) * (2 * uh * q + 6004799503160661 / 18014398509481984)| ≤ 0.68 * (U * U) := by
    rw [abs_mul]; calc _ ≤ 2.03 * (U * U) * 0.33428 := by gcongr
                     _ ≤ _ := by have : 0 ≤ U * U := mul_self_nonneg U
                                 linarith
  have k₅ : |δ * (2 * uh * (q - Q))| ≤ 0.004 * (U * U) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    calc _ ≤ 2.02 * U * (2 * 0.0041501 * (23 / 100 * U)) := by gcongr
      _ = 0.00385627292 * (U * U) := by ring
      _ ≤ _ := by have : 0 ≤ U * U := mul_self_nonneg U
                  linarith
  have k₆ : |δ * (1 / 3 - 6004799503160661 / 18014398509481984)| ≤ 0.34 * (U * U) := by
    rw [abs_mul]
    have : |(1 : ℝ) / 3 - 6004799503160661 / 18014398509481984| ≤ 0.1667 * U := by rw [hU]; norm_num [abs_le]
    calc _ ≤ 2.02 * U * (0.1667 * U) := by gcongr
      _ = 0.336734 * (U * U) := by ring
      _ ≤ _ := by have : 0 ≤ U * U := mul_self_nonneg U
                  linarith
  have k₇ : |uh * (1 / 3 - 6004799503160661 / 18014398509481984 - 6004799503160661 / 324518553658426726783156020576256)|
      ≤ 0.001 * (U * U) := by
    rw [abs_mul]
    have : |(1 : ℝ) / 3 - 6004799503160661 / 18014398509481984 - 6004799503160661 / 324518553658426726783156020576256|
        ≤ 0.1 * (U * U) := by rw [hU]; norm_num [abs_le]
    calc _ ≤ (0.0041501 : ℝ) * (0.1 * (U * U)) := by gcongr
      _ ≤ _ := by have : 0 ≤ U * U := mul_self_nonneg U
                  linarith
  have k₈ : |(uh * uh + 2 * δ * uh) * (Q - Q')| ≤ 2.17e-6 * U := by
    rw [abs_mul]
    have : |uh * uh + 2 * δ * uh| ≤ 1.7224e-5 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (2 * δ), abs_mul 2 δ, abs_two]
      have : 2 * |δ| * |uh| ≤ 2 * (2.02 * U) * 0.0041501 := by gcongr
      linarith
    calc _ ≤ (1.7224e-5 : ℝ) * (2.02 * U * (621 / 10000)) := by gcongr; exact mq.trans (by gcongr)
      _ ≤ _ := by linarith
  have k₉ : |δ * δ * Q'| ≤ 0.46 * (U * U) := by
    rw [abs_mul, abs_mul]
    calc _ ≤ 2.02 * U * (2.02 * U) * (1114 / 10000) := by gcongr
      _ = 0.454556560 * (U * U) := by ring
      _ ≤ _ := by have : 0 ≤ U * U := mul_self_nonneg U
                  linarith
  have e : w - ((uh + δ) / 3 + (uh + δ) ^ 2 * Q' - th.hi)
      = (w - (z * q + i)) + (z - uh * uh) * q + uh * uh * (q - Q) + (i - (ul * s₁ + s₂))
        + (s₂ - (uh * (6004799503160661 / 324518553658426726783156020576256) + th.lo))
        + ul * (s₁ - (2 * uh * q + 6004799503160661 / 18014398509481984))
        + (ul - δ) * (2 * uh * q + 6004799503160661 / 18014398509481984) + δ * (2 * uh * (q - Q))
        - δ * (1 / 3 - 6004799503160661 / 18014398509481984)
        - uh * (1 / 3 - 6004799503160661 / 18014398509481984 - 6004799503160661 / 324518553658426726783156020576256)
        + (th.hi + th.lo - uh * (6004799503160661 / 18014398509481984)) + (uh * uh + 2 * δ * uh) * (Q - Q') - δ * δ * Q' := by
    ring
  rw [e]
  have many : ∀ a b c d e f g h i j k l m : ℝ, |a + b + c + d + e + f + g + h - i - j + k + l - m|
      ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |i| + |j| + |k| + |l| + |m| := fun a b c d e f g h i j k l m => by
    have h₁ := abs_sub (a + b + c + d + e + f + g + h - i - j + k + l) m
    have h₂ := abs_add_le (a + b + c + d + e + f + g + h - i - j + k) l
    have h₃ := abs_add_le (a + b + c + d + e + f + g + h - i - j) k
    have h₄ := abs_sub (a + b + c + d + e + f + g + h - i) j
    have h₅ := abs_sub (a + b + c + d + e + f + g + h) i
    have h₆ := abs_add_le (a + b + c + d + e + f + g) h
    have h₇ := abs_add_le (a + b + c + d + e + f) g
    have h₈ := abs_add_le (a + b + c + d + e) f
    have h₉ := abs_add_le (a + b + c + d) e
    have g₁ := abs_add_le (a + b + c) d
    have g₂ := abs_add_le (a + b) c
    have g₃ := abs_add_le a b
    linarith
  refine (many _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  have l₁ := (st e₅ a₅).2
  have l₂ := (st e₄ a₄).2
  have l₃ := (st e₃ a₃).2
  linarith

set_option maxHeartbeats 1000000 in
/-- **The sum of the lean kernel** is within 2.1·10^-5 of U of τ·∛((f.hi + f.lo)·c), relatively. -/
theorem leanCbrtCore_err (b : Build) {t f : DD ℝ} {c τ : ℝ} (ot : t.Ok) (τ₁ : 1 ≤ τ)
    (et : |t.val - τ| ≤ 12.2 * (U * U) * τ) (d₁ : IsDouble f.hi) (hl : |f.lo * c| ≤ 1.0042 * U) (dc : IsDouble c)
    (hG : |f.hi * c - 1| ≤ 0.00415) :
    ∃ S Y, IsDouble S ∧ IsDouble Y ∧ Leads S Y ∧ b.leanCbrtCore t f c = b.fastTwoSum S Y
      ∧ |S + Y - τ * cbrt ((f.hi + f.lo) * c)| ≤ 2.1e-5 * U * τ := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  have ηs : η ≤ 1e-9 * (U * U) := by have := η_le_200; rw [UU_val]; norm_num at this ⊢; linarith
  have Uv : U ≤ 1.2e-16 := by rw [hU]; norm_num
  have UU : U * U ≤ 1.2e-16 * U := by gcongr
  have UU₀ : 0 ≤ U * U := mul_self_nonneg U
  have tri : ∀ x y : ℝ, |x| ≤ |y| + |x - y| := fun x y => by
    calc |x| = |y + (x - y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have st : ∀ {x y c : ℝ}, |x - y| ≤ U * |y| + η → |y| ≤ c → |x| ≤ c + (U * c + η) ∧ |x - y| ≤ U * c + η := fun {x y c} h hc => by
    have : U * |y| ≤ U * c := by gcongr
    have := tri x y
    constructor <;> linarith
  -- the argument of the series, its exact high part and its rounded low part
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec d₁ dc
  change |(b.twoProd f.hi c).hi + (b.twoProd f.hi c).lo - _| ≤ _ at p₃
  unfold Machine.leanCbrtCore
  dsimp only
  set p := b.twoProd f.hi c
  have G := abs_le.1 hG
  have G₁ : |f.hi * c| ≤ 1.0042 := by rw [abs_le]; constructor <;> linarith
  have q₁ := (st p₄ G₁).2
  have q₂ : |p.lo| ≤ 1.00421 * U := by
    have : U * |f.hi * c| ≤ U * 1.0042 := by gcongr
    linarith
  have P := abs_le.1 q₁
  have ph : |p.hi - 1| ≤ 0.0041501 := by rw [abs_le]; constructor <;> linarith
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  have P' := abs_le.1 ph
  have uhd : IsDouble (p.hi - 1) := by
    refine p₁.sub_of_le one ?_ ?_
    · rw [abs_of_pos (by linarith : 0 < p.hi)]; linarith
    · rw [abs_one]; linarith
  rw [b.rnd_eq uhd]
  have e₁ := b.rnd_err (f.lo * c + p.lo)
  have a₁ : |f.lo * c + p.lo| ≤ 2.01 * U := (abs_add_le _ _).trans (by linarith)
  set ul := b.rnd (f.lo * c + p.lo)
  set uh := p.hi - 1
  set δ := (f.hi + f.lo) * c - 1 - uh with hδ
  have δe : δ - (f.lo * c + p.lo) = -(p.hi + p.lo - f.hi * c) := by rw [hδ]; ring
  have δ₁ : |δ| ≤ 2.02 * U := (tri δ (f.lo * c + p.lo)).trans (by rw [δe, abs_neg]; linarith)
  have δ₂ : |ul - δ| ≤ 2.03 * (U * U) := by
    have : ul - δ = (ul - (f.lo * c + p.lo)) - (δ - (f.lo * c + p.lo)) := by ring
    rw [this, δe]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have := (st e₁ a₁).2
    linarith
  have uδ : uh + δ = (f.hi + f.lo) * c - 1 := by rw [hδ]; ring
  obtain ⟨w₁, w₂, w₃⟩ := cbrtTail_err b uhd ph δ₁ δ₂ (cbrtHorner_err b (ph.trans (by norm_num)))
  have v₁ : |uh + δ| ≤ 416 / 100000 := (abs_add_le _ _).trans (by linarith)
  have g := cbrt_series v₁
  rw [uδ] at g w₁
  rw [show 1 + ((f.hi + f.lo) * c - 1) = (f.hi + f.lo) * c by ring] at g
  have dt : IsDouble ((thirdHi : ℚ) : ℝ) := by
    rw [third_facts.1, show (6004799503160661 : ℝ) / 18014398509481984 = ((6004799503160661 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) by norm_num]
    exact isDouble_of_le (by norm_num) (by norm_num)
  obtain ⟨h₁, -, -, -, -⟩ := b.twoProd_spec uhd dt
  set q := b.horner b.cbrtCoef uh 7 0
  set th := b.twoProd uh ((thirdHi : ℚ) : ℝ)
  change |b.cbrtTail uh ul q th| ≤ _ at w₂
  change ∃ S Y, _ ∧ _ ∧ _ ∧ b.fastTwoSum _ (b.rnd (_ + b.rnd (_ + b.rnd (t.lo + b.rnd (t.hi * b.cbrtTail uh ul q th + _))))) = _ ∧ _
  set w := b.cbrtTail uh ul q th
  set u := (f.hi + f.lo) * c - 1
  -- the table's product, and its product with the high part
  have T₁ : |t.hi - τ| ≤ 2.02 * U * τ := by
    have a := ot.hi_near
    have c := abs_le.1 et
    have v : |t.val| ≤ 1.0001 * τ := by
      have : U * U * τ ≤ 1e-9 * τ := by gcongr; linarith
      rw [abs_le]; constructor <;> linarith
    have : U * |t.val| ≤ U * (1.0001 * τ) := by gcongr
    have : U * U * τ ≤ 1.2e-16 * U * τ := by gcongr
    have : 0 ≤ U * τ := by positivity
    calc |t.hi - τ| = |(t.hi - t.val) + (t.val - τ)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have Uτ₀ : 0 < U * τ := by positivity
  have Uτ : U * τ ≤ 1.2e-16 * τ := by gcongr
  have T₂ := abs_le.1 T₁
  have T₃ : 0.999999 * τ ≤ t.hi := by linarith
  have T₄ : t.hi ≤ 1.000001 * τ := by linarith
  have T₀ : 0 < t.hi := by linarith
  have tl : |t.lo| ≤ U * (1.000001 * τ) := ot.small.trans (by rw [abs_of_pos T₀]; gcongr)
  obtain ⟨r₀, -, r₂, r₃, r₄⟩ := b.twoProd_spec ot.hi h₁
  change |(b.twoProd t.hi th.hi).hi + (b.twoProd t.hi th.hi).lo - _| ≤ _ at r₂
  set h := b.twoProd t.hi th.hi
  have th₁ : |t.hi * th.hi| ≤ 0.0013901 * τ := by
    rw [abs_mul, abs_of_pos T₀]
    calc _ ≤ 1.000001 * τ * 0.00139 := by gcongr
      _ ≤ _ := by linarith
  have h₂ := st r₃ th₁
  have hl₂ : |h.lo| ≤ 0.0014 * (U * τ) := by
    have : U * |t.hi * th.hi| ≤ U * (0.0013901 * τ) := by gcongr
    have : U * U * 1 ≤ U * U * τ := by gcongr
    have : U * U * τ ≤ 1.2e-16 * U * τ := by gcongr
    linarith
  have Uτ₁ : U * (0.0013901 * τ) ≤ 1e-9 * τ := by linarith
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec ot.hi r₀ (Build.leads_of (by
    rw [abs_of_pos T₀]
    have := Build.slack_pos
    linarith [h₂.1]))
  change (b.fastTwoSum t.hi h.hi).hi + (b.fastTwoSum t.hi h.hi).lo = _ at s₂
  set s := b.fastTwoSum t.hi h.hi
  have H := abs_le.1 (h₂.1 : |h.hi| ≤ _)
  have sum₁ : |t.hi + h.hi| ≤ 1.0014 * τ := by rw [abs_le]; constructor <;> linarith
  have S₁ : |s.hi| ≤ 1.00141 * τ := by
    rw [s₃]
    have := (st (b.rnd_err (t.hi + h.hi)) sum₁).1
    linarith
  have sl : |s.lo| ≤ 1.0015 * (U * τ) := s₁.small.trans (by
    calc U * |s.hi| ≤ U * (1.00141 * τ) := by gcongr
      _ ≤ _ := by linarith)
  have S₂ : 0.99 * τ ≤ s.hi := by
    have a := abs_le.1 sl
    linarith [a.2, H.1]
  -- the low parts, each with its rounding
  have m₁ : |t.lo * th.hi| ≤ 0.0014 * (U * τ) := by
    rw [abs_mul]
    calc _ ≤ U * (1.000001 * τ) * 0.00139 := by gcongr
      _ ≤ _ := by linarith
  have tw : |t.hi * w| ≤ 1.930002e-6 * τ := by
    rw [abs_mul, abs_of_pos T₀]
    calc _ ≤ 1.000001 * τ * 1.93e-6 := by gcongr
      _ ≤ _ := by linarith
  have UUτ : U * (U * τ) ≤ 1.2e-16 * (U * τ) := by gcongr
  have ητ : η ≤ 1e-20 * (U * τ) := by
    have : U * U * 1 ≤ U * U * τ := by gcongr
    linarith
  have f₁ := b.rnd_err (t.lo * th.hi)
  have g₁ := st f₁ m₁
  set v₁' := b.rnd (t.lo * th.hi)
  have m₂ : |t.hi * w + v₁'| ≤ 1.9301e-6 * τ := (abs_add_le _ _).trans (by linarith [g₁.1])
  have f₂ := b.rnd_err (t.hi * w + v₁')
  have g₂ := st f₂ m₂
  set v₂ := b.rnd (t.hi * w + v₁')
  have m₃ : |t.lo + v₂| ≤ 1.9302e-6 * τ := (abs_add_le _ _).trans (by linarith [g₂.1])
  have f₃ := b.rnd_err (t.lo + v₂)
  have g₃ := st f₃ m₃
  set v₃ := b.rnd (t.lo + v₂)
  have m₄ : |h.lo + v₃| ≤ 1.9303e-6 * τ := (abs_add_le _ _).trans (by linarith [g₃.1])
  have f₄ := b.rnd_err (h.lo + v₃)
  have g₄ := st f₄ m₄
  set v₄ := b.rnd (h.lo + v₃)
  have m₅ : |s.lo + v₄| ≤ 1.9304e-6 * τ := (abs_add_le _ _).trans (by linarith [g₄.1])
  have f₅ := b.rnd_err (s.lo + v₄)
  have g₅ := st f₅ m₅
  set Y := b.rnd (s.lo + v₄)
  refine ⟨s.hi, Y, s₁.hi, b.rnd_double _, Build.leads_of ?_, rfl, ?_⟩
  · rw [abs_of_pos (by linarith : 0 < s.hi)]
    have := Build.slack_pos
    linarith [g₅.1]
  -- the pieces of the difference
  set Z := cbrt ((f.hi + f.lo) * c)
  set E := u / 3 + u ^ 2 * evalP cbrtQ u with hE
  have e : s.hi + Y - τ * Z = (t.val - τ) * (1 + th.hi + w) + τ * (w - (E - th.hi)) + τ * (1 + u / 3 + u ^ 2 * evalP cbrtQ u - Z)
      - t.lo * w + (Y - (s.lo + v₄)) + (v₄ - (h.lo + v₃)) + (v₃ - (t.lo + v₂)) + (v₂ - (t.hi * w + v₁')) + (v₁' - t.lo * th.hi)
      + (h.hi + h.lo - t.hi * th.hi) := by
    have : s.hi = t.hi + h.hi - s.lo := by linarith
    rw [this, hE]; unfold DD.val; ring
  have k₁ : |(t.val - τ) * (1 + th.hi + w)| ≤ 13 * (U * (U * τ)) := by
    rw [abs_mul]
    have : |1 + th.hi + w| ≤ 1.0014 := by
      have a := abs_le.1 w₃; have c := abs_le.1 w₂
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ 12.2 * (U * U) * τ * 1.0014 := by gcongr
      _ = 12.21708 * (U * (U * τ)) := by ring
      _ ≤ _ := by have : 0 ≤ U * (U * τ) := by positivity
                  linarith
  have k₂ : |τ * (w - (E - th.hi))| ≤ 1.01e-5 * (U * τ) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < τ)]
    calc _ ≤ τ * (1.01e-5 * U) := by gcongr
      _ = _ := by ring
  have k₃ : |τ * (1 + u / 3 + u ^ 2 * evalP cbrtQ u - Z)| ≤ 5.5e-8 * (U * τ) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < τ)]
    calc _ ≤ τ * (6 / 10 ^ 24) := by gcongr
      _ ≤ τ * (5.5e-8 * U) := by gcongr; rw [hU]; norm_num
      _ = _ := by ring
  have k₄ : |t.lo * w| ≤ 1.94e-6 * (U * τ) := by
    rw [abs_mul]
    calc _ ≤ U * (1.000001 * τ) * 1.93e-6 := by gcongr
      _ ≤ _ := by linarith
  have many : ∀ a b c d e f g h i j : ℝ, |a + b + c - d + e + f + g + h + i + j|
      ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |i| + |j| := fun a b c d e f g h i j => by
    have h₁ := abs_add_le (a + b + c - d + e + f + g + h + i) j
    have h₂ := abs_add_le (a + b + c - d + e + f + g + h) i
    have h₃ := abs_add_le (a + b + c - d + e + f + g) h
    have h₄ := abs_add_le (a + b + c - d + e + f) g
    have h₅ := abs_add_le (a + b + c - d + e) f
    have h₆ := abs_add_le (a + b + c - d) e
    have h₇ := abs_sub (a + b + c) d
    have h₈ := abs_add_le (a + b) c
    have h₉ := abs_add_le a b
    linarith
  rw [e]
  refine (many _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith [g₁.2, g₂.2, g₃.2, g₄.2, g₅.2]

/-! ## The lean kernel -/

theorem isDouble_scale {x : ℝ} (h : IsDouble x) {k : ℤ} (hx : 1 ≤ |x * 2 ^ k|) : IsDouble (x * 2 ^ k) := by
  obtain ⟨M, t, hM, -, rfl⟩ := h
  have e : (M : ℝ) * 2 ^ t * 2 ^ k = M * 2 ^ (t + k) := by rw [zpow_add₀ (by norm_num)]; ring
  rw [e] at hx ⊢
  refine ⟨M, t + k, hM, ?_, rfl⟩
  by_contra hc
  push Not at hc
  have b₁ : (2 : ℝ) ^ (t + k) ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have b₂ : |(M : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hM.le
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (t + k))] at hx
  have : |(M : ℝ)| * 2 ^ (t + k) ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by gcongr
  norm_num at this; linarith

theorem cbrt_zpow (k : ℤ) : cbrt ((2 : ℝ) ^ (3 * k)) = 2 ^ k := cbrt_eq (by rw [← zpow_natCast, ← zpow_mul, mul_comm k]; norm_num)

/-- ∛ of nearby arguments near 1. -/
theorem cbrt_near {s t : ℝ} (hs : 0.9 ≤ s) (ht : 0.9 ≤ t) : |cbrt s - cbrt t| ≤ |s - t| := by
  have a : 0.96 ≤ cbrt s := cube_le (by rw [cbrt_cube]; norm_num; linarith)
  have c : 0.96 ≤ cbrt t := cube_le (by rw [cbrt_cube]; norm_num; linarith)
  have e : (cbrt s - cbrt t) * (cbrt s ^ 2 + cbrt s * cbrt t + cbrt t ^ 2) = s - t := by
    linear_combination cbrt_cube s - cbrt_cube t
  have p : 1 ≤ cbrt s ^ 2 + cbrt s * cbrt t + cbrt t ^ 2 := by nlinarith
  rw [← e, abs_mul, abs_of_pos (by linarith : 0 < cbrt s ^ 2 + cbrt s * cbrt t + cbrt t ^ 2)]
  exact le_mul_of_one_le_right (abs_nonneg _) p

set_option maxHeartbeats 1000000 in
/-- **`lean::cbrt_value`** within 2.12·10^-5 of U of ∛x, relatively. -/
theorem leanCbrt_err (b : Build) {x : DD ℝ} (o : x.Ok) (h₀ : 2 ^ (-700 : ℤ) ≤ |x.hi|) (h₁ : |x.hi| ≤ 2 ^ (700 : ℤ)) :
    (b.leanCbrt x).Ok ∧ |(b.leanCbrt x).val - cbrt x.val| ≤ 2.12e-5 * U * |(b.leanCbrt x).hi|
      ∧ 2 ^ (-300 : ℤ) ≤ |(b.leanCbrt x).hi| := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  have ηs : η ≤ 1e-9 * (U * U) := by have := η_le_200; rw [UU_val]; norm_num at this ⊢; linarith
  have Uv : U ≤ 1.2e-16 := by rw [hU]; norm_num
  have a₀ : 0 < |x.hi| := lt_of_lt_of_le (by positivity) h₀
  have xn : x.hi ≠ 0 := abs_pos.1 a₀
  unfold Machine.leanCbrt
  rw [ite_eq_right xn]
  dsimp only
  have l₁ := Int.zpow_log_le_self (b := 2) (by norm_num) a₀
  have l₂ := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x.hi|
  push_cast at l₁ l₂
  set e := Int.log 2 |x.hi|
  -- the exponent, the sign, and the scaled argument
  have e₁ : -701 < e := by
    have : (2 : ℝ) ^ (-700 : ℤ) < 2 ^ (e + 1) := lt_of_le_of_lt h₀ l₂
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  have e₂ : e ≤ 700 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (l₁.trans h₁)
  set σ : ℝ := if x.hi < 0 then -1 else 1 with hσ
  have σσ : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  have σa : |σ| = 1 := by rw [hσ]; split_ifs <;> norm_num
  have σx : x.hi * σ = |x.hi| := by
    rw [hσ]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  have p : (0 : ℝ) < 2 ^ e := by positivity
  have pn : (2 : ℝ) ^ (-e) * 2 ^ e = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have q : (0 : ℝ) < 2 ^ (-e) := by positivity
  set F := |x.hi| * 2 ^ (-e) with hF
  have two : (2 : ℝ) ^ (e + 1) = 2 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  have F₁ : 1 ≤ F := by
    calc (1 : ℝ) = 2 ^ e * 2 ^ (-e) := by rw [mul_comm, pn]
      _ ≤ _ := by rw [hF]; gcongr
  have F₂ : F < 2 := by
    calc F < 2 ^ (e + 1) * 2 ^ (-e) := by rw [hF]; gcongr
      _ = 2 := by rw [two, mul_assoc, mul_comm (2 ^ e : ℝ), pn, mul_one]
  have Fx : |x.hi * 2 ^ (-e)| = F := by rw [abs_mul, abs_of_pos q]
  have fd : IsDouble (x.hi * 2 ^ (-e)) := isDouble_scale o.hi (by rw [Fx]; exact F₁)
  have f₁ : (b.ddScale x (-e)).hi = x.hi * 2 ^ (-e) := b.rnd_eq fd
  have f₂ := b.rnd_err (x.lo * 2 ^ (-e))
  change |(b.ddScale x (-e)).lo - _| ≤ _ at f₂
  set f := b.ddScale x (-e)
  have lo₁ : |x.lo * 2 ^ (-e)| ≤ U * F := by
    rw [abs_mul, abs_of_pos q, hF, ← mul_assoc]; gcongr; exact o.small
  -- the table's step
  have fa : |f.hi| = F := by rw [f₁, Fx]
  rw [fa]
  set i := ⌊(F - 1) * 128⌋.toNat with hi
  have fl₀ : 0 ≤ ⌊(F - 1) * 128⌋ := Int.floor_nonneg.2 (by nlinarith)
  have ic : ((i : ℕ) : ℝ) = ((⌊(F - 1) * 128⌋ : ℤ) : ℝ) := by
    rw [hi]; exact_mod_cast Int.toNat_of_nonneg fl₀
  have i₁ : (i : ℝ) ≤ (F - 1) * 128 := by rw [ic]; exact Int.floor_le _
  have i₂ : (F - 1) * 128 < i + 1 := by rw [ic]; exact Int.lt_floor_add_one _
  have i₃ : i < 128 := by
    have : (i : ℝ) < 128 := by linarith
    exact_mod_cast this
  obtain ⟨n₁, n₂, n₃, n₄⟩ := cbrtNum_facts i i₃
  have n₃' : ((1 - 405 / 100000 : ℚ) : ℝ) ≤ (((1 + i / 128) * (cbrtNum i / 2 ^ 11) : ℚ) : ℝ) := by exact_mod_cast n₃
  have n₄' : (((1 + (i + 1) / 128) * (cbrtNum i / 2 ^ 11) : ℚ) : ℝ) ≤ ((1 + 405 / 100000 : ℚ) : ℝ) := by exact_mod_cast n₄
  push_cast at n₃' n₄'
  have N₁ : (1025 : ℝ) ≤ cbrtNum i := by exact_mod_cast n₁
  have N₂ : (cbrtNum i : ℝ) ≤ 2048 := by exact_mod_cast n₂
  set k : ℝ := cbrtNum i / 2 ^ 11 with hk
  have k₀ : 0 < k := by rw [hk]; positivity
  have k₁ : k ≤ 1 := by rw [hk, div_le_one (by norm_num)]; norm_num; exact n₂
  have G₁ : 1 - 405 / 100000 ≤ F * k := n₃'.trans (by gcongr; linarith)
  have G₂ : F * k ≤ 1 + 405 / 100000 := le_trans (by gcongr; linarith) n₄'
  have kd : IsDouble (k * σ) := by
    have : IsDouble k := by
      have e : k = ((cbrtNum i : ℤ) : ℝ) * 2 ^ (-11 : ℤ) := by rw [hk]; push_cast; norm_num; ring
      rw [e]
      exact isDouble_of_le (by rw [abs_of_nonneg (by positivity)]; have : ((cbrtNum i : ℕ) : ℤ) ≤ 2048 := by exact_mod_cast n₂
                               omega) (by norm_num)
    rw [hσ]; split_ifs
    · rw [mul_neg_one]; exact this.neg
    · rwa [mul_one]
  have fk : f.hi * (k * σ) = F * k := by
    rw [f₁, hF]; calc _ = x.hi * σ * 2 ^ (-e) * k := by ring
                   _ = _ := by rw [σx]
  have r₀ := Int.emod_nonneg e (by norm_num : (3 : ℤ) ≠ 0)
  have r₁ := Int.emod_lt_of_pos e (by norm_num : (0 : ℤ) < 3)
  obtain ⟨t₁, t₂, t₃, t₄⟩ := cbrtTables_near b i₃ (r := e % 3) (by omega)
  set τ := cbrt (2 ^ (e % 3) * (2 ^ 11 / (cbrtNum i : ℝ))) with hτ
  set t := b.ddMul (b.cbrtTable i) (b.cbrtTable2 (e % 3))
  have flo : |f.lo| ≤ 1.00001 * (U * F) := by
    have : U * |x.lo * 2 ^ (-e)| ≤ U * (U * F) := by gcongr
    have : U * (U * F) ≤ 1.2e-16 * (U * F) := by gcongr
    have : U * U * 1 ≤ U * U * F := by gcongr
    calc |f.lo| = |x.lo * 2 ^ (-e) + (f.lo - x.lo * 2 ^ (-e))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have flk : |f.lo * (k * σ)| ≤ 1.0042 * U := by
    rw [abs_mul, abs_mul, σa, mul_one, abs_of_pos k₀]
    calc _ ≤ 1.00001 * (U * F) * k := by gcongr
      _ = 1.00001 * U * (F * k) := by ring
      _ ≤ 1.00001 * U * (1 + 405 / 100000) := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨X, Y, c₁, c₂, c₃, c₄, c₅⟩ := leanCbrtCore_err b (f := f) (c := k * σ) t₁ t₃ t₂ (f₁ ▸ fd) flk kd
    (by rw [fk, abs_le]; constructor <;> linarith)
  -- against the argument itself
  set φ := (f.hi + f.lo) * (k * σ) with hφ
  set ψ := x.val * 2 ^ (-e) * (k * σ) with hψ
  have φψ : |φ - ψ| ≤ 2.1 * (U * U) := by
    have : φ - ψ = (f.lo - x.lo * 2 ^ (-e)) * (k * σ) := by rw [hφ, hψ, f₁]; unfold DD.val; ring
    rw [this, abs_mul, abs_mul, σa, mul_one, abs_of_pos k₀]
    have h : |f.lo - x.lo * 2 ^ (-e)| ≤ 2.01 * (U * U) := by
      have : U * |x.lo * 2 ^ (-e)| ≤ U * (U * F) := by gcongr
      have : U * (U * F) ≤ U * (U * 2) := by gcongr
      linarith
    calc _ ≤ 2.01 * (U * U) * 1 := by gcongr
      _ ≤ _ := by have : 0 ≤ U * U := mul_self_nonneg U
                  linarith
  have UU : U * U ≤ 1.2e-16 * U := by gcongr
  have φ₁ : 0.9959 ≤ φ := by
    have a := abs_le.1 flk
    rw [hφ, add_mul, fk]; linarith
  have φ₂ : φ ≤ 1.005 := by
    have a := abs_le.1 flk
    rw [hφ, add_mul, fk]; linarith
  have ψ₁ : 0.99 ≤ ψ := by have a := abs_le.1 φψ; linarith
  have mv := (cbrt_near (by linarith : (0.9 : ℝ) ≤ φ) (by linarith : (0.9 : ℝ) ≤ ψ)).trans φψ
  -- ∛ of the whole argument, from its parts
  have whole : τ * cbrt ψ * 2 ^ (e / 3) = cbrt (x.val * σ) := by
    rw [← cbrt_zpow, hτ, ← cbrt_mul, ← cbrt_mul]
    congr 1
    have d : 3 * (e / 3) = e - e % 3 := by omega
    have N₀ : (cbrtNum i : ℝ) ≠ 0 := by linarith
    have z : (2 : ℝ) ^ (e % 3) * 2 ^ (3 * (e / 3)) = 2 ^ e := by rw [← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [hψ, hk]
    calc _ = x.val * σ * (2 ^ (-e) * (2 ^ (e % 3) * 2 ^ (3 * (e / 3)))) := by field_simp
      _ = _ := by rw [z, pn, mul_one]
  have sg : cbrt (x.val * σ) * σ = cbrt x.val := by
    rw [hσ]; split_ifs
    · rw [mul_neg_one, mul_neg_one, cbrt_neg, neg_neg]
    · rw [mul_one, mul_one]
  have wv : X + Y = (b.leanCbrtCore t f (k * σ)).val := by rw [c₄]; exact (b.fastTwoSum_spec c₁ c₂ c₃).2.1.symm
  have wo : (b.leanCbrtCore t f (k * σ)).Ok := by rw [c₄]; exact (b.fastTwoSum_spec c₁ c₂ c₃).1
  set w := b.leanCbrtCore t f (k * σ)
  have cφ₁ : 0.9986 ≤ cbrt φ := cube_le (by rw [cbrt_cube]; norm_num; linarith)
  have w₁ : 0.9985 * τ ≤ w.hi := by
    have a := (abs_le.1 c₅).1
    rw [wv] at a
    have : 0.9986 * τ ≤ τ * cbrt φ := by rw [mul_comm]; gcongr
    have : U * τ ≤ 1.2e-16 * τ := by gcongr
    have v : 0 < w.val := by linarith
    have n := (abs_le.1 wo.hi_near).1
    rw [abs_of_pos v] at n
    have : U * w.val ≤ 1.2e-16 * w.val := by gcongr
    linarith
  have w₀ : 0 < w.hi := by linarith
  obtain ⟨v₁, v₂, v₃, -⟩ := b.ddScale_normal c₁ c₂ c₃ c₄ (P := -1) (m := e / 3)
    (by rw [abs_of_pos w₀]; norm_num; linarith) (by norm_num) (by omega)
  set v := b.ddScale w (e / 3)
  have m₀ : (0 : ℝ) < 2 ^ (e / 3) := by positivity
  have vh : |v.hi * σ| = v.hi := by rw [abs_mul, σa, mul_one, v₂, abs_of_pos (by positivity)]
  have small : (2 : ℝ) ^ (-240 : ℤ) ≤ 2 ^ (e / 3) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [vh]
  refine ⟨?_, ?_, ?_⟩
  · rw [hσ]; split_ifs
    · simpa [Machine.ddNeg] using v₁.neg
    · simpa using v₁
  · have e₁ : (⟨v.hi * σ, v.lo * σ⟩ : DD ℝ).val - cbrt x.val = (v.val - cbrt (x.val * σ)) * σ := by
      rw [← sg]; unfold DD.val; ring
    rw [e₁, abs_mul, σa, mul_one, ← whole]
    have e₂ : v.val - τ * cbrt ψ * 2 ^ (e / 3) = (v.val - w.val * 2 ^ (e / 3)) + (X + Y - τ * cbrt φ) * 2 ^ (e / 3)
        + τ * (cbrt φ - cbrt ψ) * 2 ^ (e / 3) := by rw [wv]; ring
    have a₁ : |(X + Y - τ * cbrt φ) * 2 ^ (e / 3)| ≤ 2.1e-5 * U * τ * 2 ^ (e / 3) := by
      rw [abs_mul, abs_of_pos m₀]; gcongr
    have a₂ : |τ * (cbrt φ - cbrt ψ) * 2 ^ (e / 3)| ≤ τ * (2.1 * (U * U)) * 2 ^ (e / 3) := by
      rw [abs_mul, abs_mul, abs_of_pos m₀, abs_of_pos (by linarith : 0 < τ)]; gcongr
    have a₃ : U * (0.9985 * τ * 2 ^ (e / 3)) ≤ U * v.hi := by rw [v₂]; gcongr
    have a₄ : U * U * (τ * 2 ^ (e / 3)) ≤ 1.2e-16 * U * (τ * 2 ^ (e / 3)) := by gcongr
    have a₅ : η ≤ 1e-9 * (U * (τ * 2 ^ (e / 3))) := by
      have h₁ : η ≤ 2 ^ (-800 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h₂ : (2 : ℝ) ^ (-800 : ℤ) ≤ 2 ^ (-100 : ℤ) * 2 ^ (-240 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h₃ : (2 : ℝ) ^ (-100 : ℤ) ≤ 1e-9 * U := by rw [hU]; norm_num
      calc η ≤ 2 ^ (-100 : ℤ) * 2 ^ (-240 : ℤ) := h₁.trans h₂
        _ ≤ 1e-9 * U * (1 * 2 ^ (e / 3)) := by rw [one_mul]; gcongr
        _ ≤ 1e-9 * U * (τ * 2 ^ (e / 3)) := by gcongr
        _ = _ := by ring
    have a₆ : 0 < U * (τ * 2 ^ (e / 3)) := by positivity
    rw [e₂]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    linarith
  · rw [v₂]
    have : (2 : ℝ) ^ (-300 : ℤ) ≤ 0.98 * 2 ^ (-240 : ℤ) := by
      have h : (2 : ℝ) ^ (-300 : ℤ) ≤ 2 ^ (-1 : ℤ) * 2 ^ (-240 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h' : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      have : (0 : ℝ) < 2 ^ (-240 : ℤ) := by positivity
      rw [h'] at h; linarith
    calc _ ≤ 0.98 * (2 : ℝ) ^ (-240 : ℤ) := this
      _ ≤ 0.98 * 1 * 2 ^ (e / 3) := by rw [mul_one]; gcongr
      _ ≤ w.hi * 2 ^ (e / 3) := by gcongr; linarith

end Libq
