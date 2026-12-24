module

public import Libq.DDRead
public import Libq.OneInput

/-!
# The double-double tier's decision on a kernel's result

`dd_decide` (include/q/math/detail/tiers.hpp), with the factor from a value to its index. Where it decides, every value
within 2^-54 of a notch of the true one rounds to the same index: the integer path, whose interval is narrower than
that at its last precision, then decides too.
-/

@[expose] public section

namespace Libq

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorRing α] (b : Machine α)

/-- `s`: the notch's q over its p. -/
def ddFactor (o : Out) : DD α := b.ddDiv (b.partDD o.q) (b.partDD o.p)
/-- `t`: the value index of `v`. -/
def ddValueIndex (o : Out) (v : DD α) : DD α :=
  let s := b.ddFactor o
  if o.Dyadic then ⟨b.rnd (v.hi * s.hi), b.rnd (v.lo * s.hi)⟩ else b.ddMul v s
/-- `dd_decide`, up to the index. -/
def ddTry (o : Out) (inRange : Bool) (lo hi margin : α) (v : DD α) (bound : α) : Option ℤ :=
  let t := b.ddValueIndex o v
  b.ddDecide o inRange lo hi margin (b.rnd (3 / 2 * (b.ddFactor o).hi)) bound t.hi t.lo

end Machine

/-- What `dd_output` and the code's constants give: a notch of at most 256 bits, a range `[lo, hi]` around the output's
of at most 95 bits, and the margin for its largest index. -/
structure DdConsts (o : Out) (lo hi margin : ℝ) : Prop where
  p_lt : o.p < 2 ^ 256
  q_lt : o.q < 2 ^ 256
  lo_le : lo ≤ o.first
  hi_ge : o.last ≤ hi
  most_le : Machine.ddMost lo hi ≤ 2 ^ 95
  margin_ge : 0.99 * ((if o.Dyadic then 0 else Machine.ddMost lo hi / 2 ^ 100) + (Machine.ddMost lo hi * U + 2) * (2 * U)) ≤ margin

/-! ## The factor -/

theorem partDD_pow (b : Build) (a : ℕ) : b.partDD (2 ^ a) = ⟨2 ^ a, 0⟩ := by
  have pa : IsDouble ((2 : ℝ) ^ a) := by have := isDouble_zpow (e := a) (by omega); exact_mod_cast this
  unfold Machine.partDD
  split_ifs with h
  · obtain ⟨s₁, s₂⟩ := intDD_spec b (n := ((2 ^ a : ℕ) : ℤ)) (by rw [Nat.abs_cast]; exact_mod_cast h.le)
    have hi : (b.intDD ((2 ^ a : ℕ) : ℤ)).hi = 2 ^ a := by
      change b.rnd _ = _
      have : (((((2 ^ a : ℕ) : ℤ) - ((2 ^ a : ℕ) : ℤ) % 2 ^ 32 : ℤ) : ℝ) + ((((2 ^ a : ℕ) : ℤ) % 2 ^ 32 : ℤ) : ℝ)) = 2 ^ a := by
        push_cast; ring
      rw [this]; exact b.rnd_eq pa
    have lo : (b.intDD ((2 ^ a : ℕ) : ℤ)).lo = 0 := by
      have c : (((2 ^ a : ℕ) : ℤ) : ℝ) = 2 ^ a := by push_cast; rfl
      unfold DD.val at s₂; rw [hi, c] at s₂; linarith
    calc b.intDD ((2 ^ a : ℕ) : ℤ) = ⟨(b.intDD ((2 ^ a : ℕ) : ℤ)).hi, (b.intDD ((2 ^ a : ℕ) : ℤ)).lo⟩ := rfl
      _ = _ := by rw [hi, lo]
  · have ha : 64 ≤ a := by
      by_contra hc
      exact h (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have sz : ((2 ^ a : ℕ) : ℤ).natAbs.size = a + 1 := by rw [Int.natAbs_natCast, Nat.size_pow]
    unfold Machine.ofFixed
    dsimp only
    rw [sz, Int.natAbs_natCast, ite_eq_right (by omega)]
    have e₁ : 2 ^ a / 2 ^ (a + 1 - 53) = 2 ^ 52 := by
      rw [Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
    have e₂ : 2 ^ a % 2 ^ (a + 1 - 53) = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))
    rw [e₁, e₂, Nat.zero_div]
    have e₃ : ((2 ^ 52 : ℕ) : ℝ) * 2 ^ (((a + 1 - 53 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 2 ^ a := by
      rw [show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [e₃]
    simp [Machine.fastTwoSum, b.rnd_eq pa, b.rnd_zero]

theorem log2_lt_of_pow {n k : ℕ} (h : n < 2 ^ k) (hn : 0 < n) : n.log2 < k := (Nat.log2_lt hn.ne').2 h

/-- On a dyadic notch the factor is exact; else it is within `26·U²`. -/
theorem ddFactor_spec (b : Build) {o : Out} (p₁ : o.p < 2 ^ 256) (q₁ : o.q < 2 ^ 256) :
    (b.ddFactor o).Ok ∧ |(b.ddFactor o).val - o.factor| ≤ 25.7 / 2 ^ 106 * o.factor ∧ (o.Dyadic → (b.ddFactor o).hi = o.factor)
      ∧ 2 ^ (-256 : ℤ) ≤ o.factor ∧ o.factor ≤ 2 ^ (256 : ℤ) := by
  obtain ⟨a₁, a₂⟩ := partDD_spec b o.q
  obtain ⟨c₁, c₂⟩ := partDD_spec b o.p
  have pr : (1 : ℝ) ≤ o.p := by exact_mod_cast o.hp
  have qr : (1 : ℝ) ≤ o.q := by exact_mod_cast o.hq
  have pb : (o.p : ℝ) ≤ 2 ^ 256 := by exact_mod_cast p₁.le
  have qb : (o.q : ℝ) ≤ 2 ^ 256 := by exact_mod_cast q₁.le
  have f₀ : 0 < o.factor := by unfold Out.factor; positivity
  have qa : |(o.q : ℝ)| = o.q := abs_of_pos (by linarith)
  obtain ⟨r₁, r₂⟩ := ratio_near b (n := o.q) (d := o.p) (e := 2) (f := 2) (g := 4) a₁ c₁ (.inr (by rw [qa]; exact qr)) pr pb
    (by rw [qa]; exact a₂) c₂ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨r₁, ?_, fun hd => ?_, ?_, ?_⟩
  · change |(b.ddFactor o).val - o.factor| ≤ _ * |o.factor| at r₂
    rw [abs_of_pos f₀] at r₂
    refine r₂.trans ?_
    gcongr; norm_num
  · -- powers of two all the way
    obtain ⟨hp, hq⟩ := hd
    have la := log2_lt_of_pow q₁ o.hq
    have lc := log2_lt_of_pow p₁ o.hp
    set a := o.q.log2
    set c := o.p.log2
    have P : b.partDD o.p = ⟨2 ^ c, 0⟩ := by rw [hp]; exact partDD_pow b c
    have Q : b.partDD o.q = ⟨2 ^ a, 0⟩ := by rw [hq]; exact partDD_pow b a
    have dz : ∀ e : ℤ, -1074 ≤ e → b.rnd (2 ^ e) = 2 ^ e := fun e h => b.rnd_eq (isDouble_zpow h)
    have nz : ∀ k : ℕ, (2 : ℝ) ^ k = 2 ^ (k : ℤ) := fun k => (zpow_natCast _ _).symm
    have i : b.rnd (1 / (2 : ℝ) ^ c) = 2 ^ (-(c : ℤ)) := by
      rw [one_div, nz, ← zpow_neg]; exact dz _ (by omega)
    have q : b.rnd ((2 : ℝ) ^ a * 2 ^ (-(c : ℤ))) = 2 ^ ((a : ℤ) - c) := by
      rw [nz, ← zpow_add₀ (by norm_num)]; exact dz _ (by omega)
    have back : (2 : ℝ) ^ ((a : ℤ) - c) * 2 ^ c = 2 ^ a := by
      rw [nz, nz, ← zpow_add₀ (by norm_num)]; congr 1; ring
    have pa : b.rnd ((2 : ℝ) ^ a) = 2 ^ a := by rw [nz]; exact dz _ (by omega)
    have pz : ∀ n (x : ℝ), b.prod n x 0 = 0 := fun n x => by unfold Machine.prod; simp [b.rnd_zero]
    have hr : b.ddFactor o = ⟨2 ^ ((a : ℤ) - c), 0⟩ := by
      unfold Machine.ddFactor
      rw [P, Q]
      simp only [Machine.ddDiv, Machine.twoProd, Machine.fastTwoSum, i, q, back, pa, pz, sub_self, b.rnd_zero, zero_mul,
        add_zero, dz ((a : ℤ) - c) (by omega)]
    rw [hr]
    change (2 : ℝ) ^ ((a : ℤ) - c) = o.q / o.p
    rw [hp, hq, zpow_sub₀ (by norm_num)]; push_cast; rfl
  · unfold Out.factor
    rw [le_div_iff₀ (by linarith), zpow_neg]
    calc ((2 : ℝ) ^ (256 : ℤ))⁻¹ * o.p ≤ (2 ^ (256 : ℤ))⁻¹ * 2 ^ 256 := by gcongr
      _ = 1 := by rw [show (2 : ℝ) ^ (256 : ℤ) = 2 ^ 256 by norm_cast]; exact inv_mul_cancel₀ (by positivity)
      _ ≤ _ := qr
  · unfold Out.factor
    rw [div_le_iff₀ (by linarith)]
    calc (o.q : ℝ) ≤ 2 ^ 256 := qb
      _ = 2 ^ (256 : ℤ) * 1 := by rw [mul_one]; norm_cast
      _ ≤ _ := by gcongr

/-! ## The decision -/

/-- A decision leaves a bound below half a notch. -/
theorem bound_small (b : Build) {o : Out} {inRange : Bool} {lo hi margin c bound tHi tLo : ℝ} {j : ℤ}
    (h : b.ddDecide o inRange lo hi margin c bound tHi tLo = some j) : b.rnd (b.prod 0 bound c + margin) ≤ 0.51 := by
  have hU := U_val
  have hη := η_pos
  have hη' : η ≤ 1 / 1000000 := by have := η_le_200; norm_num at this ⊢; linarith
  by_contra hc
  push Not at hc
  simp only [Machine.ddDecide] at h
  split at h
  · cases h
  set bt := b.rnd (b.prod 0 bound c + margin)
  set u := b.rnd (b.rnd (tHi - b.nint tHi) + tLo)
  by_cases hm : o.mode.isNearest = true
  · simp only [hm, ite_true] at h
    split_ifs at h with ht
    have h₁ := (abs_nonneg _).trans ht.le
    have h₂ := b.rnd_err (1 / 2 - bt)
    have h₃ : |1 / 2 - bt| = bt - 1 / 2 := by rw [abs_of_neg (by linarith)]; ring
    rw [h₃, hU] at h₂
    linarith [(abs_le.1 h₂).2]
  · have hm' : o.mode.isNearest = false := by simpa using hm
    simp only [hm', Bool.false_eq_true, ite_false] at h
    split_ifs at h with ht
    set d := b.rnd (u - ⌊u⌋)
    have h₂ := b.rnd_err (1 - d)
    have l₂ := Int.lt_floor_add_one u
    have l₁ := Int.floor_le u
    have h₃ := b.rnd_err (u - ⌊u⌋)
    rw [abs_of_nonneg (by linarith : 0 ≤ u - ⌊u⌋), hU] at h₃
    have h₄ : |1 - d| ≤ 0.491 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.1 h₃).2, ht.1]
    rw [hU] at h₂
    linarith [(abs_le.1 h₂).2, (abs_le.1 h₄).2, ht.2]

/-- A pair as the operations leave it, or one so far below every notch that its parts' ratio does not matter: halving may
round a low part next to the least doubles. -/
def DD.Fair (x : DD ℝ) : Prop :=
  x.Ok ∨ (IsDouble x.hi ∧ IsDouble x.lo ∧ |x.hi| ≤ 2 ^ (-500 : ℤ) ∧ |x.lo| ≤ 2 ^ (-500 : ℤ))
instance {x : DD ℝ} : Coe x.Ok x.Fair := ⟨.inl⟩

/-- The product of so small a pair and a factor of at most 2^257. -/
theorem ddMul_tiny (b : Build) {x y : DD ℝ} (h₁ : |x.hi| ≤ 2 ^ (-500 : ℤ)) (h₂ : |x.lo| ≤ 2 ^ (-500 : ℤ)) (h₃ : |y.hi| ≤ 2 ^ (257 : ℤ))
    (h₄ : |y.lo| ≤ 2 ^ (257 : ℤ)) : |(b.ddMul x y).hi| ≤ 1 / 2 ^ 200 ∧ |(b.ddMul x y).lo| ≤ 1 / 2 ^ 200 ∧ |x.val * y.val| ≤ 1 / 2 ^ 200 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 2 ^ 240 := ⟨_, rfl⟩
  have ε₀ : 0 < ε := by rw [hε]; positivity
  have le : (2 : ℝ) ^ (-500 : ℤ) * 2 ^ (257 : ℤ) ≤ ε := by
    have e : (1 : ℝ) / 2 ^ 240 = 2 ^ (-240 : ℤ) := by rw [zpow_neg, one_div]; rfl
    rw [hε, e, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have pr : ∀ {p q : ℝ}, |p| ≤ 2 ^ (-500 : ℤ) → |q| ≤ 2 ^ (257 : ℤ) → |p * q| ≤ ε := fun hp hq => (abs_mul_le hp hq).trans le
  have ηε : η ≤ ε := by
    have e : (1 : ℝ) / 2 ^ 240 = 2 ^ (-240 : ℤ) := by rw [zpow_neg, one_div]; rfl
    rw [hε, e]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- each rounding at most doubles, and adds less than ε
  have up : ∀ {t T : ℝ}, |t| ≤ T → |b.rnd t| ≤ 2 * T + ε := fun {t T} h => by
    have r := b.rnd_err t
    have a := abs_sub_abs_le_abs_sub (b.rnd t) t
    have := abs_nonneg t
    rw [U_val] at r; linarith
  have upp : ∀ {n} {p q : ℝ}, |p * q| ≤ ε → |b.prod n p q| ≤ 3 * ε := fun {n p q} h => by
    unfold Machine.prod; split_ifs
    · linarith
    · exact (up h).trans (by linarith)
  have p₁ := pr h₁ h₃
  have p₂ := upp (n := 20) (pr h₁ h₄)
  have p₃ := upp (n := 21) (pr h₂ h₃)
  have tot : (1 : ℝ) / 2 ^ 200 = 2 ^ 40 * ε := by rw [hε]; norm_num
  rw [tot]
  refine ⟨?_, ?_, ?_⟩
  · unfold Machine.ddMul Machine.twoProd Machine.fastTwoSum
    dsimp only
    have a₁ := up p₁
    have a₂ := up ((abs_sub _ _).trans (add_le_add p₁ a₁))
    have a₃ := up ((abs_add_le _ _).trans (add_le_add p₂ p₃))
    have a₄ := up ((abs_add_le _ _).trans (add_le_add a₂ a₃))
    have a₅ := up ((abs_add_le _ _).trans (add_le_add a₁ a₄))
    refine a₅.trans ?_; norm_num; linarith
  · unfold Machine.ddMul Machine.twoProd Machine.fastTwoSum
    dsimp only
    have a₁ := up p₁
    have a₂ := up ((abs_sub _ _).trans (add_le_add p₁ a₁))
    have a₃ := up ((abs_add_le _ _).trans (add_le_add p₂ p₃))
    have a₄ := up ((abs_add_le _ _).trans (add_le_add a₂ a₃))
    have a₅ := up ((abs_add_le _ _).trans (add_le_add a₁ a₄))
    have a₆ := up ((abs_sub _ _).trans (add_le_add a₅ a₁))
    have a₇ := up ((abs_sub _ _).trans (add_le_add a₄ a₆))
    refine a₇.trans ?_; norm_num; linarith
  · have e : x.val * y.val = x.hi * y.hi + x.hi * y.lo + x.lo * y.hi + x.lo * y.lo := by unfold DD.val; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    have := pr h₁ h₄; have := pr h₂ h₃; have := pr h₂ h₄
    have : 4 * ε ≤ 2 ^ 40 * ε := by gcongr; norm_num
    linarith

/-- The factor of the bound: 1.5 of the notch's, but for its rounding. -/
theorem ddFactor_ge (b : Build) {o : Out} (p₁ : o.p < 2 ^ 256) (q₁ : o.q < 2 ^ 256) :
    1.49 * o.factor ≤ b.rnd (3 / 2 * (b.ddFactor o).hi) := by
  obtain ⟨s₁, s₂, -, s₄, -⟩ := ddFactor_spec b p₁ q₁
  have hU := U_val
  have f₀ : 0 < o.factor := lt_of_lt_of_le (by positivity) s₄
  have sv : |(b.ddFactor o).val| ≤ 1.00001 * o.factor := by
    have := abs_sub_abs_le_abs_sub (b.ddFactor o).val o.factor
    rw [abs_of_pos f₀] at this; norm_num at s₂ ⊢; linarith
  have shi : 0.99999 * o.factor ≤ (b.ddFactor o).hi := by
    have h₁ := (abs_le.1 s₁.hi_near).1
    have h₂ := (abs_le.1 s₂).1
    rw [hU] at h₁
    norm_num at h₁ h₂ ⊢; linarith
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |3 / 2 * (b.ddFactor o).hi| := by
    rw [abs_of_pos (by linarith)]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-256 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ o.factor := s₄
      _ ≤ _ := by linarith
  have := (abs_le.1 (b.rnd_err_normal big)).1
  rw [abs_of_pos (by linarith), hU] at this
  linarith

/-- **The decision on a kernel's result**: what it decides is the rounded index of every value within 2^-54 of a notch of
the true one. -/
theorem ddTry_input (b : Build) {o : Out} {inRange : Bool} {lo hi margin : ℝ} (h : DdConsts o lo hi margin) {v : DD ℝ}
    {bound y : ℝ} (hv : v.Fair) (b₀ : 0 ≤ bound) (hy : |v.val - y| ≤ 1.2 * bound) (hr : inRange = true → o.Holds y) {j : ℤ}
    (hj : b.ddTry o inRange lo hi margin v bound = some j) {y' : ℝ} (near : |o.index y' - o.index y| ≤ U / 2) :
    Build.DdInput o margin (b.rnd (3 / 2 * (b.ddFactor o).hi)) bound (b.ddValueIndex o v).hi (b.ddValueIndex o v).lo
      (if o.Dyadic then 0 else Machine.ddMost lo hi / 2 ^ 100) (Machine.ddMost lo hi * U) y' := by
  obtain ⟨p₁, q₁, l₁, l₂, l₃, l₄⟩ := h
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := ddFactor_spec b p₁ q₁
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have small := bound_small b hj
  have cge := ddFactor_ge b p₁ q₁
  change b.ddDecide _ _ _ _ _ _ _ _ _ = _ at hj
  set s := b.ddFactor o
  set f := o.factor with hf
  have f₀ : 0 < f := lt_of_lt_of_le (by positivity) s₄
  set m := Machine.ddMost lo hi with hm
  have first_last : (o.first : ℝ) ≤ o.last := by exact_mod_cast o.hr
  have m₁ : -lo ≤ m := le_max_left _ _
  have m₂ : hi ≤ m := le_max_right _ _
  have m₀ : 0 ≤ m := by linarith
  -- the factor's high part
  have sv : |s.val| ≤ 1.00001 * f := by
    have := abs_sub_abs_le_abs_sub s.val f
    rw [abs_of_pos f₀] at this; norm_num at s₂ ⊢; linarith
  have sh := s₁.hi_le
  rw [hU] at sh
  set c := b.rnd (3 / 2 * s.hi)
  have bf : 0 ≤ bound * f := by positivity
  -- the bound in notches is below 0.35
  have Mb : bound * f ≤ 0.3431 := by
    have hb : 1.49 * (bound * f) ≤ bound * c := by
      calc _ = bound * (1.49 * f) := by ring
        _ ≤ _ := by gcongr
    have p₀ := (abs_le.1 (b.prod_err 0 bound c)).1
    have bc : 0 ≤ bound * c := by linarith
    rw [abs_of_nonneg bc] at p₀
    have mar : 0 ≤ margin := by
      refine le_trans ?_ l₄
      have := U_pos
      split_ifs <;> positivity
    have r₀ := (abs_le.1 (b.rnd_err (b.prod 0 bound c + margin))).1
    have prod₀ : 0 ≤ b.prod 0 bound c + η := by rw [hU] at p₀; linarith
    have hη'' : η ≤ 1e-9 := by norm_num at hη' ⊢; linarith
    rcases abs_cases (b.prod 0 bound c + margin) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e, hU] at r₀ <;> rw [hU] at p₀ <;> linarith
  have vy : |v.val * f - o.index y| ≤ 1.2 * (bound * f) := by
    rw [o.index_eq, ← sub_mul, abs_mul, abs_of_pos f₀]
    calc _ ≤ 1.2 * bound * f := by gcongr
      _ = _ := by ring
  -- where the caller promises the range, the index is in it
  have inside : inRange = true → |v.val * f| ≤ m + 0.412 := fun hi' => by
    obtain ⟨h₁, h₂⟩ := hr hi'
    obtain ⟨h₃, h₄⟩ := abs_le.1 vy
    rw [abs_le]; constructor <;> linarith
  -- the computed index
  have value : ∃ δ, |(b.ddValueIndex o v).val - v.val * f| ≤ δ ∧ IsDouble (b.ddValueIndex o v).hi
      ∧ |(b.ddValueIndex o v).lo| ≤ U * |(b.ddValueIndex o v).hi| + U ∧
      (|(b.ddValueIndex o v).hi| ≤ 1.001 * m + 1 / 2 → δ ≤ 3 / 4 * (if o.Dyadic then 0 else m / 2 ^ 100) + U / 4)
      ∧ (inRange = true → |(b.ddValueIndex o v).hi| ≤ 1.001 * m + 1 / 2) := by
    have us : η ≤ 1e-40 := by norm_num at hη' ⊢; linarith
    rcases hv with hv | ⟨vh, vl, v₁, v₂⟩
    swap
    · -- a pair far below the notch has an index far below 1
      have small₁ : (1 : ℝ) / 2 ^ 200 ≤ 1e-50 := by norm_num
      unfold Machine.ddValueIndex
      dsimp only
      split_ifs with hd
      · have sf := s₃ hd
        change s.hi = f at sf
        rw [show b.ddFactor o = s from rfl, sf]
        obtain ⟨hp, hq⟩ := hd
        have fz : f = 2 ^ ((o.q.log2 : ℤ) - o.p.log2) := by
          rw [hf, Out.factor, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
          congr 1 <;> exact_mod_cast (by assumption)
        have r₁ := b.rnd_mul_zpow vh ((o.q.log2 : ℤ) - o.p.log2)
        have r₂ := b.rnd_mul_zpow vl ((o.q.log2 : ℤ) - o.p.log2)
        rw [← fz] at r₁ r₂
        have fb : |f| ≤ 2 ^ (257 : ℤ) := by
          rw [abs_of_pos f₀]; exact s₅.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
        have t : (2 : ℝ) ^ (-500 : ℤ) * 2 ^ (257 : ℤ) ≤ 1 / 2 ^ 200 := by
          have e : (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) := by rw [zpow_neg, one_div]; rfl
          rw [e, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have q₁ := ((abs_mul_le v₁ fb).trans t).trans small₁
        have q₂ := ((abs_mul_le v₂ fb).trans t).trans small₁
        have a₁ := abs_sub_abs_le_abs_sub (b.rnd (v.hi * f)) (v.hi * f)
        have a₂ := abs_sub_abs_le_abs_sub (b.rnd (v.lo * f)) (v.lo * f)
        have nn := abs_nonneg (b.rnd (v.hi * f))
        refine ⟨2 * η, ?_, b.rnd_double _, ?_, fun _ => ?_, fun _ => ?_⟩
        · calc _ = |(b.rnd (v.hi * f) - v.hi * f) + (b.rnd (v.lo * f) - v.lo * f)| := by unfold DD.val; congr 1; ring
            _ ≤ _ := abs_add_le _ _
            _ ≤ _ := by linarith
        · change |b.rnd (v.lo * f)| ≤ U * |b.rnd (v.hi * f)| + U
          rw [U_val]; linarith
        · rw [U_val]; linarith
        · change |b.rnd (v.hi * f)| ≤ _; linarith
      · have sb : |s.hi| ≤ 2 ^ (257 : ℤ) ∧ |s.lo| ≤ 2 ^ (257 : ℤ) := by
          have e : (2 : ℝ) ^ (257 : ℤ) = 2 * 2 ^ (256 : ℤ) := by rw [show (257 : ℤ) = 256 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
          have l := s₁.small
          have := abs_nonneg s.hi; have := abs_nonneg s.val
          rw [U_val] at l
          rw [e]; constructor <;> linarith
        obtain ⟨t₁, t₂, t₃⟩ := ddMul_tiny b v₁ v₂ sb.1 sb.2
        change ∃ δ, |(b.ddMul v s).val - v.val * f| ≤ δ ∧ IsDouble (b.ddMul v s).hi ∧ |(b.ddMul v s).lo| ≤ U * |(b.ddMul v s).hi| + U ∧
          (|(b.ddMul v s).hi| ≤ 1.001 * m + 1 / 2 → δ ≤ 3 / 4 * (m / 2 ^ 100) + U / 4)
          ∧ (inRange = true → |(b.ddMul v s).hi| ≤ 1.001 * m + 1 / 2)
        have t₄ := t₁.trans small₁; have t₅ := t₂.trans small₁; have t₆ := t₃.trans small₁
        have nn := abs_nonneg (b.ddMul v s).hi
        have vf : |v.val * f| ≤ 1.1e-50 := by
          have e : |v.val * f| = |v.val| * f := by rw [abs_mul, abs_of_pos f₀]
          have e' : |v.val * s.val| = |v.val| * |s.val| := abs_mul _ _
          have sv' : 0.99 * f ≤ |s.val| := by
            have := (abs_le.1 s₂).1; have := le_abs_self s.val
            norm_num at *; linarith
          have : |v.val| * (0.99 * f) ≤ |v.val| * |s.val| := by gcongr
          rw [e]; rw [e'] at t₆; linarith
        have tv := abs_add_le (b.ddMul v s).hi (b.ddMul v s).lo
        refine ⟨1e-49, ?_, b.rnd_double _, ?_, fun _ => ?_, fun _ => ?_⟩
        · have : |(b.ddMul v s).val| ≤ 2e-50 := by
            change |(b.ddMul v s).hi + (b.ddMul v s).lo| ≤ _; linarith
          exact (abs_sub _ _).trans (by linarith)
        · rw [U_val]; norm_num at t₅ ⊢; linarith
        · have : 0 ≤ m / 2 ^ 100 := by positivity
          rw [U_val]; norm_num at this ⊢; linarith
        · norm_num at t₄ ⊢; linarith
    unfold Machine.ddValueIndex
    dsimp only
    split_ifs with hd
    · -- a power of two
      have sf := s₃ hd
      change s.hi = f at sf
      rw [show b.ddFactor o = s from rfl, sf]
      obtain ⟨hp, hq⟩ := hd
      have fz : f = 2 ^ ((o.q.log2 : ℤ) - o.p.log2) := by
        rw [hf, Out.factor, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
        congr 1 <;> exact_mod_cast (by assumption)
      have r₁ := b.rnd_mul_zpow hv.hi ((o.q.log2 : ℤ) - o.p.log2)
      have r₂ := b.rnd_mul_zpow hv.lo ((o.q.log2 : ℤ) - o.p.log2)
      rw [← fz] at r₁ r₂
      have hb := hv.small
      have lo₁ : |v.lo * f| ≤ U * |v.hi * f| := by
        rw [abs_mul, abs_mul, ← mul_assoc]; gcongr
      have a₁ := abs_sub_abs_le_abs_sub (b.rnd (v.lo * f)) (v.lo * f)
      have a₂ := abs_sub_abs_le_abs_sub (v.hi * f) (b.rnd (v.hi * f))
      rw [abs_sub_comm] at a₂
      refine ⟨2 * η, ?_, b.rnd_double _, ?_, fun _ => ?_, fun hi' => ?_⟩
      · calc _ = |(b.rnd (v.hi * f) - v.hi * f) + (b.rnd (v.lo * f) - v.lo * f)| := by unfold DD.val; congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by linarith
      · change |b.rnd (v.lo * f)| ≤ U * |b.rnd (v.hi * f)| + U
        rw [hU] at *; linarith
      · rw [hU]; linarith
      · have h₁ := inside hi'
        have a₃ := abs_sub_abs_le_abs_sub (b.rnd (v.hi * f)) (v.hi * f)
        have h₂ : |v.hi * f| ≤ (1 + 2 * U) * |v.val * f| := by
          rw [abs_mul, abs_mul, ← mul_assoc]; gcongr; exact hv.hi_le
        change |b.rnd (v.hi * f)| ≤ _
        rw [hU] at h₂; linarith
    · obtain ⟨t₁, t₂⟩ := b.ddMul_err hv s₁
      change (b.ddMul v s).Ok at t₁
      change |(b.ddMul v s).val - v.val * s.val| ≤ _ at t₂
      change ∃ δ, |(b.ddMul v s).val - v.val * f| ≤ δ ∧ IsDouble (b.ddMul v s).hi ∧ |(b.ddMul v s).lo| ≤ U * |(b.ddMul v s).hi| + U ∧
        (|(b.ddMul v s).hi| ≤ 1.001 * m + 1 / 2 → δ ≤ 3 / 4 * (m / 2 ^ 100) + U / 4)
        ∧ (inRange = true → |(b.ddMul v s).hi| ≤ 1.001 * m + 1 / 2)
      have hv₁ := hv.hi_le
      rw [hU] at hv₁
      have vs : |v.hi| * |s.hi| ≤ 1.0001 * |v.val * f| := by
        rw [abs_mul, abs_of_pos f₀]
        have h₁ : |v.hi| ≤ 1.00001 * |v.val| := by linarith [abs_nonneg v.val]
        have h₂ : |s.hi| ≤ 1.00002 * f := by linarith
        calc _ ≤ (1.00001 * |v.val|) * (1.00002 * f) := by gcongr
          _ = 1.0000300002 * (|v.val| * f) := by ring
          _ ≤ _ := by gcongr; norm_num
      have vd : |v.val * (s.val - f)| ≤ 25.7 / 2 ^ 106 * |v.val * f| := by
        rw [abs_mul, abs_mul, abs_of_pos f₀]
        calc _ ≤ |v.val| * (25.7 / 2 ^ 106 * f) := by gcongr
          _ = _ := by ring
      rw [UU_val] at t₂
      have err : |(b.ddMul v s).val - v.val * f| ≤ 33.8 / 2 ^ 106 * |v.val * f| + 8 * η := by
        calc _ = |((b.ddMul v s).val - v.val * s.val) + v.val * (s.val - f)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by linarith [abs_nonneg (v.val * f)]
      have hi₁ := t₁.hi_le
      have hi₂ := t₁.val_le
      have k₁ := abs_sub_abs_le_abs_sub (b.ddMul v s).val (v.val * f)
      have k₂ := abs_sub_abs_le_abs_sub (v.val * f) (b.ddMul v s).val
      rw [abs_sub_comm] at k₂
      rw [hU] at hi₁ hi₂
      refine ⟨_, err, t₁.hi, t₁.small.trans (by linarith [U_pos]), fun h' => ?_, fun hi' => ?_⟩
      · rw [hU]
        norm_num at k₂ err ⊢; linarith [abs_nonneg (b.ddMul v s).hi]
      · have h₁ := inside hi'
        have e₁ : |(b.ddMul v s).val| ≤ 1.0000001 * |v.val * f| + 8 * η := by
          have : 33.8 / 2 ^ 106 * |v.val * f| ≤ 0.0000001 * |v.val * f| := by gcongr; norm_num
          linarith
        linarith [abs_nonneg (v.val * f), abs_nonneg (b.ddMul v s).val]
  obtain ⟨δ, v₁, v₂, v₃, v₄, v₅⟩ := value
  set t := b.ddValueIndex o v
  have U₀ := U_pos
  -- the range check, or the promise, bounds the index
  have most : |t.hi| ≤ 1.001 * m + 1 / 2 := by
    cases hi' : inRange with
    | true => exact v₅ hi'
    | false =>
      simp only [Machine.ddDecide] at hj
      split at hj
      · cases hj
      next hrange =>
      simp only [hi', true_and, not_not] at hrange
      have near₁ := abs_le.1 (b.nint_near t.hi)
      exact abs_le.2 ⟨by linarith [hrange.1], by linarith [hrange.2]⟩
  have low : |t.lo| ≤ 1.001 * (m * U) + 2 * U := by
    refine v₃.trans ?_
    have : U * |t.hi| ≤ U * (1.001 * m + 1 / 2) := by gcongr
    linarith
  refine ⟨cge, b₀, by split_ifs <;> positivity, by positivity, l₄, v₂, low, ?_⟩
  have e : t.hi + t.lo - o.index y' = (t.val - v.val * f) + (v.val * f - o.index y) - (o.index y' - o.index y) := by
    unfold DD.val; ring
  rw [e]
  have v₆ := v₄ most
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

/-- What it decides is right, for the true value and for every one as near as that. -/
theorem ddTry_sound (b : Build) {o : Out} {inRange : Bool} {lo hi margin : ℝ} (h : DdConsts o lo hi margin) {v : DD ℝ}
    {bound y : ℝ} (hv : v.Fair) (b₀ : 0 ≤ bound) (hy : |v.val - y| ≤ 1.2 * bound) (hr : inRange = true → o.Holds y) {j : ℤ}
    (hj : b.ddTry o inRange lo hi margin v bound = some j) {y' : ℝ} (near : |o.index y' - o.index y| ≤ U / 2) :
    j = round o.mode (o.index y') := b.ddDecide_sound (ddTry_input b h hv b₀ hy hr hj near) hj

/-- **The integer path decides too**, at a precision whose interval is below 2^-54 of a notch, where every value as near
as that to the true one rounds to one index. -/
theorem decide_of_near {o : Out} {y : ℝ} {j : ℤ} (sound : ∀ y', |o.index y' - o.index y| ≤ U / 2 → j = round o.mode (o.index y'))
    {a : Approx} (ha : a.Holds y) (he : a.error ≠ 2 ^ 64 - 1) (hn : 2 * a.error * 2 ^ (-a.scale) * o.factor ≤ U / 2) :
    (o.decide a).isSome := by
  have hs : (0 : ℝ) < 2 ^ (-a.scale) := by positivity
  obtain ⟨l₁, l₂⟩ := ha.le
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  have ends : ∀ n : ℤ, |(n : ℝ) * 2 ^ (-a.scale) - y| ≤ 2 * a.error * 2 ^ (-a.scale) → o.exactIndex n a.scale = j :=
    fun n h' => by
      rw [o.exactIndex_eq]
      refine (sound _ ?_).symm
      rw [o.index_eq, o.index_eq, ← sub_mul, abs_mul, abs_of_pos f₀]
      exact (mul_le_mul_of_nonneg_right h' f₀.le).trans hn
  have lo := ends (a.value - a.error) (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
  have hi := ends (a.value + a.error) (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
  unfold Out.decide
  rw [lo, hi]
  split_ifs <;> simp_all

theorem decide_of_dd (b : Build) {o : Out} {inRange : Bool} {lo hi margin : ℝ} (h : DdConsts o lo hi margin) {v : DD ℝ}
    {bound y : ℝ} (hv : v.Fair) (b₀ : 0 ≤ bound) (hy : |v.val - y| ≤ 1.2 * bound) (hr : inRange = true → o.Holds y) {j : ℤ}
    (hj : b.ddTry o inRange lo hi margin v bound = some j) {a : Approx} (ha : a.Holds y) (he : a.error ≠ 2 ^ 64 - 1)
    (hn : 2 * a.error * 2 ^ (-a.scale) * o.factor ≤ U / 2) : (o.decide a).isSome :=
  decide_of_near (fun _ near => ddTry_sound b h hv b₀ hy hr hj near) ha he hn

/-! ## The decision on a sum left as it is -/

/-- What `dd_decide` reads of a kernel's value whose low part is past the high one's last place: the same two doubles
on a dyadic notch, where only their size enters, else their normalized sum. -/
def Machine.quickPair {α : Type} [Field α] [LinearOrder α] (b : Machine α) (o : Out) (v : DD α) : DD α :=
  if o.Dyadic then v else b.twoSum v.hi v.lo

/-- The constants for such a value, whose low part is at most `L`. -/
structure QuickConsts (o : Out) (lo hi margin L : ℝ) : Prop where
  p_lt : o.p < 2 ^ 256
  q_lt : o.q < 2 ^ 256
  L_nonneg : 0 ≤ L
  dyadic : o.Dyadic → 0.99 * ((L * o.factor + 2) * (2 * U)) ≤ margin
  other : ¬o.Dyadic → DdConsts o lo hi margin

/-- The decision on it. -/
theorem quickTry_input (b : Build) {o : Out} {inRange : Bool} {lo hi margin L : ℝ} (h : QuickConsts o lo hi margin L)
    {v : DD ℝ} {bound y : ℝ} (d₁ : IsDouble v.hi) (d₂ : IsDouble v.lo) (hl : |v.lo| ≤ L)
    (b₀ : 0 ≤ bound) (hy : |v.val - y| ≤ 1.2 * bound) (hr : inRange = true → o.Holds y) {j : ℤ}
    (hj : b.ddTry o inRange lo hi margin (b.quickPair o v) bound = some j) {y' : ℝ} (near : |o.index y' - o.index y| ≤ U / 2) :
    ∃ ε W, Build.DdInput o margin (b.rnd (3 / 2 * (b.ddFactor o).hi)) bound (b.ddValueIndex o (b.quickPair o v)).hi
      (b.ddValueIndex o (b.quickPair o v)).lo ε W y' := by
  obtain ⟨p₁, q₁, L₀, l₁, l₂⟩ := h
  by_cases hd : o.Dyadic
  swap
  · -- normalized first
    have e : b.quickPair o v = b.twoSum v.hi v.lo := ite_eq_right hd
    obtain ⟨s₁, s₂, -⟩ := b.twoSum_spec d₁ d₂
    rw [e] at hj ⊢
    exact ⟨_, _, ddTry_input b (l₂ hd) s₁ b₀ (by rw [s₂]; exact hy) hr hj near⟩
  have e : b.quickPair o v = v := ite_eq_left hd
  rw [e]
  obtain ⟨-, -, s₃, s₄, -⟩ := ddFactor_spec b p₁ q₁
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  set f := o.factor with hf
  have f₀ : 0 < f := lt_of_lt_of_le (by positivity) s₄
  have fz : f = 2 ^ ((o.q.log2 : ℤ) - o.p.log2) := by
    obtain ⟨hp, hq⟩ := hd
    rw [hf, Out.factor, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    congr 1 <;> exact_mod_cast (by assumption)
  have r₁ := b.rnd_mul_zpow d₁ ((o.q.log2 : ℤ) - o.p.log2)
  have r₂ := b.rnd_mul_zpow d₂ ((o.q.log2 : ℤ) - o.p.log2)
  rw [← fz] at r₁ r₂
  have t : b.ddValueIndex o v = ⟨b.rnd (v.hi * f), b.rnd (v.lo * f)⟩ := by
    unfold Machine.ddValueIndex; dsimp only; rw [ite_eq_left hd, s₃ hd]
  rw [t]
  have small : 2 * η ≤ U / 2 := by rw [hU]; norm_num at hη' ⊢; linarith
  have lf : |v.lo * f| ≤ L * f := by rw [abs_mul, abs_of_pos f₀]; gcongr
  have Lf : 0 ≤ L * f := by positivity
  refine ⟨0, L * f, ddFactor_ge b p₁ q₁, b₀, le_rfl, Lf, by rw [zero_add]; exact l₁ hd, b.rnd_double _, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (b.rnd (v.lo * f)) (v.lo * f)
    change |b.rnd (v.lo * f)| ≤ _
    have := U_pos
    linarith
  · have vy : |v.val * f - o.index y| ≤ 1.2 * (bound * f) := by
      rw [o.index_eq, ← sub_mul, abs_mul, abs_of_pos f₀]
      calc _ ≤ 1.2 * bound * f := by gcongr
        _ = _ := by ring
    have split : b.rnd (v.hi * f) + b.rnd (v.lo * f) - o.index y'
        = (b.rnd (v.hi * f) - v.hi * f) + (b.rnd (v.lo * f) - v.lo * f) + (v.val * f - o.index y)
          - (o.index y' - o.index y) := by unfold DD.val; ring
    change |b.rnd (v.hi * f) + b.rnd (v.lo * f) - o.index y'| ≤ _
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    have : 0 ≤ bound * f := by positivity
    linarith

end Libq
