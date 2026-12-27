module

public import Libq.CbrtCall
public import Libq.InvHyp
public import Libq.SqrtCall
public import Libq.PowCall

/-!
# Exact roots and powers in doubles

`double_cbrt`, `double_hypot` and `double_pow` (include/q/math/detail/tiers.hpp) look for an exact result in doubles, where a
rounded value next to it decides nothing under a directed mode. What they answer is the true value, and the integer path
finds the same exact result (`cbrt_known`, `hypot_known`, `pow_known`): an answer from the table, as the determinism
theorems ask.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `exact_range`. -/
def ExactRange {α : Type} [Field α] [LinearOrder α] (x : α) : Prop := 1 / 2 ^ 300 ≤ |x| ∧ |x| ≤ 2 ^ 300
instance {α : Type} [Field α] [LinearOrder α] (x : α) : Decidable (ExactRange x) := by unfold ExactRange; infer_instance

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `exact_product`. -/
def ExactProduct (x y p : α) : Prop := b.rnd (x * y - p) = 0
instance (x y p : α) : Decidable (b.ExactProduct x y p) := by unfold ExactProduct; infer_instance

/-- `double_cbrt`, from its candidate y for the root. -/
def doubleCbrt (y x : α) : Option α :=
  if x = 0 then some 0 else if ExactRange x ∧ b.ExactProduct (b.rnd (y * y)) y x then some y else none

def doubleHypot (x y : α) : Option α :=
  if x = 0 ∨ y = 0 then some |b.rnd (x + y)|
  else
    let p := b.rnd (x * x); let q := b.rnd (y * y); let s := b.twoSum p q; let r := b.root s.hi
    if ExactRange x ∧ ExactRange y ∧ b.ExactProduct x x p ∧ b.ExactProduct y y q ∧ s.lo = 0 ∧ b.ExactProduct r r s.hi
    then some r else none

/-- `double_pow`'s square roots, until the exponent is whole. -/
def doubleRoots : ℕ → α → ℚ → Option (α × ℤ)
  | 0, x, e => if e.den = 1 then some (x, e.num) else none
  | n + 1, x, e =>
    if e.den = 1 then some (x, e.num)
    else if b.ExactProduct (b.root x) (b.root x) x then doubleRoots n (b.root x) (2 * e) else none
/-- A product, where it is exact. -/
def exactTimes (x y : α) : Option α := if b.ExactProduct x y (b.rnd (x * y)) then some (b.rnd (x * y)) else none
/-- Its power by squaring, for `m < 2^n`. -/
def doublePower : ℕ → ℕ → α → α → Option α
  | 0, _, _, y => some y
  | n + 1, m, x, y =>
    if m = 0 then some y
    else (if m % 2 = 1 then b.exactTimes y x else some y).bind fun y' =>
      if m / 2 = 0 then some y' else (b.exactTimes x x).bind fun x' => doublePower n (m / 2) x' y'
def doublePow (x : α) (e : ℚ) : Option α :=
  if 0 < x ∧ ExactRange x ∧ |e| ≤ 1024 then
    (b.doubleRoots 10 x e).bind fun s =>
      (if s.2 < 0 then (if b.ExactProduct (b.rnd (1 / s.1)) s.1 1 then some (b.rnd (1 / s.1)) else none) else some s.1).bind
        fun r => (b.doublePower 21 s.2.natAbs r 1).bind fun y => if ExactRange y then some y else none
  else none

end Machine

/-! ## Exact products -/

theorem Mult.eq_zero_of_rnd (b : Build) {e : ℤ} {z : ℝ} (m : Mult e z) (he : -1060 ≤ e) (h : b.rnd z = 0) : z = 0 := by
  by_contra hz
  have l := m.le_abs hz
  have r := b.rnd_err z
  rw [h, zero_sub, abs_neg] at r
  have hU := U_val
  have c : (2 : ℝ) ^ (-1060 : ℤ) = 32768 * η := by
    unfold η; rw [show (32768 : ℝ) = 2 ^ (15 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  have t : (2 : ℝ) ^ (-1060 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  have hη := η_pos
  rw [hU] at r; linarith

/-- A double of at least 2^-k is a multiple of 2^-(k + 53). -/
theorem IsDouble.mult_of_le {x : ℝ} (h : IsDouble x) {k : ℕ} (hk : 1 / 2 ^ k ≤ |x|) : Mult (-(k + 53 : ℕ)) x := by
  obtain ⟨e, -, m, s⟩ := h.mult
  refine m.mono ?_
  by_contra hc
  push Not at hc
  have t : (2 : ℝ) ^ e ≤ 2 ^ (-(k + 53 : ℕ) - 1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have eq : (2 : ℝ) ^ 53 * 2 ^ (-(k + 53 : ℕ) - 1 : ℤ) = 1 / 2 ^ k / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, pow_add]; field_simp
  have p : (0 : ℝ) < 1 / 2 ^ k := by positivity
  have : ((2 : ℝ) ^ 53 - 1) * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-(k + 53 : ℕ) - 1 : ℤ) := by gcongr; linarith
  linarith

theorem exact_product (b : Build) {x y p : ℝ} {i j k : ℕ} (hx : IsDouble x) (hy : IsDouble y) (hp : IsDouble p)
    (x₀ : 1 / 2 ^ i ≤ |x|) (y₀ : 1 / 2 ^ j ≤ |y|) (p₀ : 1 / 2 ^ k ≤ |p|) (ij : i + j ≤ 900) (hk : k ≤ 900)
    (h : b.ExactProduct x y p) : x * y = p := by
  have m₁ := ((hx.mult_of_le x₀).mul (hy.mult_of_le y₀)).mono (f := -1060) (by push_cast; omega)
  have m₂ := (hp.mult_of_le p₀).mono (f := -1060) (by push_cast; omega)
  exact sub_eq_zero.1 ((m₁.sub m₂).eq_zero_of_rnd b le_rfl h)

/-- A square against its own rounding. -/
theorem exact_square (b : Build) {x : ℝ} (hx : IsDouble x) (x₀ : 1 / 2 ^ 300 ≤ |x|) (h : b.ExactProduct x x (b.rnd (x * x))) :
    b.rnd (x * x) = x * x := by
  have m := (hx.mult_of_le x₀).mul (hx.mult_of_le x₀)
  exact (sub_eq_zero.1 ((m.sub (b.rnd_mult' m (by norm_num))).eq_zero_of_rnd b (by norm_num) h)).symm

theorem IsDouble.rat {x : ℝ} (h : IsDouble x) : ∃ r : ℚ, (r : ℝ) = x := by
  obtain ⟨m, e, -, -, rfl⟩ := h
  exact ⟨m * 2 ^ e, by push_cast; rfl⟩

theorem Call.tableEntry_exact {c : Call} {o : Out} {r : ℚ} (h : c.exact = some r) (n : ℕ) :
    c.tableEntry o n = some (o.correct r) := by
  unfold Call.tableEntry; rw [h]

/-! ## ∛ and hypot -/

theorem abs_num_div (r : ℚ) : |r| = (r.num.natAbs : ℚ) / r.den := by
  have d : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  conv_lhs => rw [← Rat.num_div_den r]
  rw [abs_div, abs_of_pos d, Nat.cast_natAbs, Int.cast_abs]

theorem sqrtExact_square (r : ℚ) : sqrtExact (r ^ 2) = some |r| := by
  have d : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have s : iroot 2 ((r ^ 2).num.natAbs * (r ^ 2).den) = r.num.natAbs * r.den := by
    rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow, ← mul_pow]
    exact (iroot_spec (.inl rfl) _).unique ⟨le_rfl, Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by norm_num)⟩
  unfold sqrtExact
  dsimp only
  rw [s, ite_eq_left (by rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow]; ring), abs_num_div, Rat.den_pow]
  congr 1; push_cast; field_simp

theorem cbrtExact_cube (r : ℚ) : cbrtExact (r ^ 3) = some r := by
  have d : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have s : iroot 3 ((r ^ 3).num.natAbs * (r ^ 3).den * (r ^ 3).den) = r.num.natAbs * r.den * r.den := by
    rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow, ← mul_pow, ← mul_pow]
    exact (iroot_spec (.inr rfl) _).unique ⟨le_rfl, Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by norm_num)⟩
  have a := abs_num_div r
  unfold cbrtExact
  dsimp only
  rw [s, ite_eq_left (by rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow]; ring)]
  congr 1
  have q : ((r.num.natAbs * r.den * r.den : ℕ) : ℚ) / ((r ^ 3).den : ℕ) = |r| := by
    rw [a, Rat.den_pow]; push_cast; field_simp
  have neg : (r ^ 3).num < 0 ↔ r < 0 := by rw [Rat.num_neg]; exact Odd.pow_neg_iff (by decide)
  split_ifs with h
  · rw [neg_div, q, abs_of_neg (neg.1 h), neg_neg]
  · rw [q, abs_of_nonneg (not_lt.1 fun k => h (neg.2 k))]

set_option exponentiation.threshold 700 in
/-- **What `double_cbrt` answers** is the integer path's exact result, for any candidate whose square is a double (the code
rounds the float root to 20 bits). -/
theorem cbrt_known (b : Build) {o : Out} {x : ℚ} (hx : IsDouble (x : ℝ)) {y v : ℝ} (hy : IsDouble y) (hy' : IsDouble (y * y))
    (h : b.doubleCbrt y x = some v) (bits W : ℕ) (quick : ℕ → Quick) :
    (cbrtCall x bits W quick).tableEntry o 0 = some (o.correct v) := by
  unfold Machine.doubleCbrt at h
  by_cases x₀ : (x : ℝ) = 0
  · rw [ite_eq_left x₀, Option.some.injEq] at h
    have : x = 0 := by exact_mod_cast x₀
    rw [this, ← h, Call.tableEntry_exact (c := cbrtCall 0 bits W quick) cbrtExact_zero, Rat.cast_zero]
  rw [ite_eq_right x₀] at h
  split_ifs at h with c
  rw [Option.some.injEq] at h
  subst h
  obtain ⟨⟨r₁, r₂⟩, p⟩ := c
  rw [b.rnd_eq hy'] at p
  -- the candidate is not tiny
  have y₁ : 1 / 2 ^ 101 ≤ |y| := by
    by_contra hc
    push Not at hc
    unfold Machine.ExactProduct at p
    have e := b.rnd_err (y * y * y - x)
    rw [p, zero_sub, abs_neg] at e
    have small : |y * y * y| ≤ 1 / 2 ^ 303 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (1 : ℝ) / 2 ^ 101 * (1 / 2 ^ 101) * (1 / 2 ^ 101) := by gcongr
        _ = _ := by rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add]; norm_num
    have t := abs_sub_abs_le_abs_sub (x : ℝ) (y * y * y)
    rw [abs_sub_comm] at t
    have hη : η ≤ 1 / 2 ^ 303 := by
      unfold η; rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have q : (1 : ℝ) / 2 ^ 300 = 8 * (1 / 2 ^ 303) := by rw [pow_add 2 300 3]; field_simp; norm_num
    have := U_val
    have pos : (0 : ℝ) < 1 / 2 ^ 303 := by positivity
    rw [this] at e
    linarith
  have y₂ : 1 / 2 ^ 202 ≤ |y * y| := by
    have e : (1 : ℝ) / 2 ^ 202 = 1 / 2 ^ 101 * (1 / 2 ^ 101) := by rw [div_mul_div_comm, ← pow_add, one_mul]
    rw [abs_mul, e]; gcongr
  have cube := exact_product b hy' hy hx y₂ y₁ r₁ (by norm_num) (by norm_num) p
  obtain ⟨r, rfl⟩ := hy.rat
  have e : x = r ^ 3 := by
    have : ((x : ℚ) : ℝ) = ((r ^ 3 : ℚ) : ℝ) := by rw [← cube]; push_cast; ring
    exact_mod_cast this
  exact Call.tableEntry_exact (by change cbrtExact x = _; rw [e]; exact cbrtExact_cube r) 0

set_option exponentiation.threshold 700 in
/-- **What `double_hypot` answers** is the integer path's exact result. -/
theorem hypot_known (b : Build) {o : Out} {x y : ℚ} (hx : IsDouble (x : ℝ)) (hy : IsDouble (y : ℝ)) {v : ℝ}
    (h : b.doubleHypot x y = some v) (near W : ℕ) (quick : ℕ → Quick) :
    (hypotCall x y near W quick).tableEntry o 0 = some (o.correct v) := by
  -- a rational whose square is x² + y²
  suffices key : ∃ r : ℚ, (r : ℝ) = v ∧ 0 ≤ r ∧ x ^ 2 + y ^ 2 = r ^ 2 by
    obtain ⟨r, rfl, r₀, e⟩ := key
    refine Call.tableEntry_exact ?_ 0
    change sqrtExact (x ^ 2 + y ^ 2) = _
    rw [e, sqrtExact_square, abs_of_nonneg r₀]
  unfold Machine.doubleHypot at h
  by_cases z : (x : ℝ) = 0 ∨ (y : ℝ) = 0
  · rw [ite_eq_left z, Option.some.injEq] at h
    rcases z with z | z
    · have x₀ : x = 0 := by exact_mod_cast z
      refine ⟨|y|, ?_, abs_nonneg _, by rw [x₀, sq_abs]; ring⟩
      rw [← h, z, zero_add, b.rnd_eq hy, Rat.cast_abs]
    · have y₀ : y = 0 := by exact_mod_cast z
      refine ⟨|x|, ?_, abs_nonneg _, by rw [y₀, sq_abs]; ring⟩
      rw [← h, z, add_zero, b.rnd_eq hx, Rat.cast_abs]
  rw [ite_eq_right z] at h
  dsimp only at h
  split_ifs at h with c
  rw [Option.some.injEq] at h
  obtain ⟨⟨x₁, -⟩, ⟨y₁, -⟩, p, q, lo, s⟩ := c
  rw [exact_square b hx x₁ p, exact_square b hy y₁ q] at lo s h
  have dx : IsDouble ((x : ℝ) * x) := by rw [← exact_square b hx x₁ p]; exact b.rnd_double _
  have dy : IsDouble ((y : ℝ) * y) := by rw [← exact_square b hy y₁ q]; exact b.rnd_double _
  obtain ⟨-, sum, -⟩ := b.twoSum_spec dx dy
  unfold DD.val at sum
  rw [lo, add_zero] at sum
  have ds : IsDouble (b.twoSum ((x : ℝ) * x) ((y : ℝ) * y)).hi := (b.twoSum_spec dx dy).1.hi
  rw [sum] at s h ds
  set S := (x : ℝ) * x + y * y with hS
  have S₁ : 1 / 2 ^ 600 ≤ S := by
    have : (1 : ℝ) / 2 ^ 600 = 1 / 2 ^ 300 * (1 / 2 ^ 300) := by rw [div_mul_div_comm, ← pow_add]; norm_num
    have t : (1 : ℝ) / 2 ^ 300 * (1 / 2 ^ 300) ≤ |(x : ℝ)| * |(x : ℝ)| := by gcongr
    rw [abs_mul_abs_self] at t
    have := mul_self_nonneg (y : ℝ); linarith
  have root : 1 / 2 ^ 300 ≤ b.root S := by
    rw [b.root_eq]
    have d : IsDouble (1 / 2 ^ 300 : ℝ) := by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; exact isDouble_zpow (by norm_num)
    rw [← b.rnd_eq d]
    refine b.rnd_mono (le_sqrt_of_sq_le (le_trans (le_of_eq ?_) S₁))
    rw [div_pow, ← pow_mul]; norm_num
  have dr : IsDouble (b.root S) := by rw [b.root_eq]; exact b.rnd_double _
  have sq := exact_product b dr dr ds (root.trans (le_abs_self _)) (root.trans (le_abs_self _)) (S₁.trans (le_abs_self _))
    (by norm_num) (by norm_num) s
  obtain ⟨r, hr⟩ := dr.rat
  refine ⟨r, hr.trans h, ?_, ?_⟩
  · have : (0 : ℝ) ≤ r := by rw [hr]; exact le_trans (by positivity) root
    exact_mod_cast this
  · have : ((x ^ 2 + y ^ 2 : ℚ) : ℝ) = ((r ^ 2 : ℚ) : ℝ) := by push_cast; rw [hr, _root_.sq (b.root S), sq, hS]; ring
    exact_mod_cast this

/-! ## The integer path's exact power -/

theorem rootBits_eq {q : ℕ} (hq : q ≠ 0) (R : ℕ) : ∀ i r, r ≤ R → R < r + 2 ^ i → rootBits (R ^ q) q i r = R
  | 0, r, h₁, h₂ => by unfold rootBits; omega
  | i + 1, r, h₁, h₂ => by
    unfold rootBits
    rw [pow_succ] at h₂
    by_cases h : r + 2 ^ i ≤ R
    · rw [ite_eq_left (Nat.pow_le_pow_left h q)]; exact rootBits_eq hq R i _ h (by omega)
    · rw [ite_eq_right (fun k => h ((Nat.pow_le_pow_iff_left hq).1 k))]; exact rootBits_eq hq R i _ h₁ (by omega)

theorem exactRoot_pow {q : ℕ} (hq : q ≠ 0) (R : ℕ) : exactRoot (R ^ q) q = some R := by
  unfold exactRoot
  by_cases h : q = 1 ∨ R ^ q = 0 ∨ R ^ q = 1
  · rw [ite_eq_left h]
    rcases h with h | h | h
    · rw [h, pow_one]
    · rw [h, (pow_eq_zero_iff hq).1 h]
    · rw [h, (Nat.pow_eq_one.1 h).resolve_right hq]
  rw [ite_eq_right h]
  dsimp only
  have r : rootBits (R ^ q) q (((R ^ q).size + q - 1) / q) 0 = R := by
    refine rootBits_eq hq R _ 0 (Nat.zero_le _) ?_
    rw [zero_add, ← Nat.pow_lt_pow_iff_left hq, ← pow_mul]
    refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_)
    have a := Nat.div_add_mod ((R ^ q).size + q - 1) q
    have c := Nat.mod_lt ((R ^ q).size + q - 1) (Nat.pos_of_ne_zero hq)
    rw [mul_comm]; omega
  rw [r, ite_eq_left rfl]

/-- An exact power is found where its parts fit. -/
theorem exactPow_isSome {PL : ℕ} {x e ρ : ℚ} (ρ₀ : 0 < ρ) (h : x = ρ ^ e.den) (s₁ : e.den.size ≤ 31) (s₂ : e.num.natAbs.size ≤ 31)
    (s₃ : ρ ≠ 1 → e.num.natAbs * (ρ.num.natAbs.size + ρ.den.size) ≤ 64 * PL - 8) : (exactPow PL x e).isSome := by
  unfold exactPow
  by_cases h₁ : e = 0 ∨ x = 1
  · rw [ite_eq_left h₁]; rfl
  rw [ite_eq_right h₁]
  push Not at h₁
  have ρ₁ : ρ ≠ 1 := fun k => h₁.2 (by rw [h, k, one_pow])
  have num : x.num.natAbs = ρ.num.natAbs ^ e.den := by rw [h, Rat.num_pow, Int.natAbs_pow]
  have den : x.den = ρ.den ^ e.den := by rw [h, Rat.den_pow]
  have n₀ : 0 < ρ.num.natAbs := Int.natAbs_pos.2 (Rat.num_pos.2 ρ₀).ne'
  have big : e.den < max x.num.natAbs.size x.den.size := by
    rw [lt_max_iff, Nat.lt_size, Nat.lt_size, num, den]
    by_cases n₁ : 2 ≤ ρ.num.natAbs
    · exact .inl (Nat.pow_le_pow_left n₁ _)
    · refine .inr (Nat.pow_le_pow_left ?_ _)
      by_contra d
      have d₁ : ρ.den = 1 := by have := ρ.den_pos; omega
      have n₂ : ρ.num = 1 := by have := Rat.num_pos.2 ρ₀; omega
      exact ρ₁ (by rw [← Rat.num_div_den ρ, d₁, n₂]; norm_num)
  rw [ite_eq_right (by omega), num, den, exactRoot_pow e.den_nz, exactRoot_pow e.den_nz]
  dsimp only
  rw [ite_eq_right (by have := s₃ ρ₁; omega)]; rfl

/-- The bits of a power's base, times the power. -/
theorem power_bits {n m T : ℕ} (hn : 2 ≤ n) (h : n ^ m < 2 ^ T) : m < T ∧ m * n.size ≤ 2 * T := by
  obtain ⟨L, hL⟩ : ∃ L, n.size = L + 1 := ⟨n.size - 1, by have := Nat.lt_size.2 (show 2 ^ 1 ≤ n by omega); omega⟩
  have l₁ : 2 ^ L ≤ n := Nat.lt_size.1 (by omega)
  have l₂ : 1 ≤ L := by have := Nat.lt_size.2 (show 2 ^ 1 ≤ n by omega); omega
  have k : L * m < T := by
    refine (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (lt_of_le_of_lt ?_ h)
    rw [pow_mul]; exact Nat.pow_le_pow_left l₁ m
  have : m ≤ L * m := Nat.le_mul_of_pos_left m l₂
  exact ⟨by omega, by rw [hL]; nlinarith⟩

/-- The parts of a base whose power is a double from 2^-300 to 2^300. -/
theorem power_sizes {ρ : ℚ} (ρ₀ : 0 < ρ) (ρ₁ : ρ ≠ 1) {m : ℕ} (d : IsDouble ((ρ ^ m : ℚ) : ℝ))
    (v₀ : 1 / 2 ^ 300 ≤ ((ρ ^ m : ℚ) : ℝ)) (v₁ : ((ρ ^ m : ℚ) : ℝ) ≤ 2 ^ 300) :
    m * (ρ.num.natAbs.size + ρ.den.size) ≤ 2040 := by
  have den : ρ.den ^ m ≤ 2 ^ 353 := by
    obtain ⟨M, hM⟩ := d.mult_of_le (v₀.trans (le_abs_self _))
    have e : ρ ^ m = (M : ℚ) / ((2 ^ 353 : ℤ) : ℚ) := by
      have : ((ρ ^ m : ℚ) : ℝ) = ((M / ((2 ^ 353 : ℤ) : ℚ) : ℚ) : ℝ) := by
        rw [hM, zpow_neg, zpow_natCast]; rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_pow, Int.cast_ofNat, div_eq_mul_inv]
      exact_mod_cast this
    have dv := Rat.den_dvd M (2 ^ 353)
    rw [Rat.divInt_eq_div, ← e, Rat.den_pow] at dv
    have dv' : ρ.den ^ m ∣ 2 ^ 353 := by exact_mod_cast dv
    exact Nat.le_of_dvd (by positivity) dv'
  have num : ρ.num.natAbs ^ m ≤ 2 ^ 653 := by
    have a := abs_num_div (ρ ^ m)
    rw [abs_of_pos (by positivity), Rat.num_pow, Rat.den_pow, Int.natAbs_pow] at a
    have dp : (0 : ℝ) < ((ρ.den ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos ρ.den_pos m
    have a' : ((ρ ^ m : ℚ) : ℝ) = ((ρ.num.natAbs ^ m : ℕ) : ℝ) / ((ρ.den ^ m : ℕ) : ℝ) := by rw [a]; push_cast; rfl
    rw [a', div_le_iff₀ dp] at v₁
    have den' : ((ρ.den ^ m : ℕ) : ℝ) ≤ 2 ^ 353 := by exact_mod_cast den
    have : ((ρ.num.natAbs ^ m : ℕ) : ℝ) ≤ ((2 ^ 653 : ℕ) : ℝ) := by
      simp only [Nat.cast_pow] at v₁ den' ⊢
      rw [Nat.cast_ofNat]
      calc _ ≤ (2 : ℝ) ^ 300 * ρ.den ^ m := v₁
        _ ≤ 2 ^ 300 * 2 ^ 353 := by gcongr
        _ = _ := by rw [← pow_add]
    exact Nat.cast_le.1 this
  set_option exponentiation.threshold 700 in
  have num' : ρ.num.natAbs ^ m < 2 ^ 654 := lt_of_le_of_lt num (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have den' : ρ.den ^ m < 2 ^ 354 := lt_of_le_of_lt den (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have n₀ : 0 < ρ.num.natAbs := Int.natAbs_pos.2 (Rat.num_pos.2 ρ₀).ne'
  have d₀ := ρ.den_pos
  rw [mul_add]
  by_cases n₁ : 2 ≤ ρ.num.natAbs
  · obtain ⟨a₁, a₂⟩ := power_bits n₁ num'
    by_cases d₁ : 2 ≤ ρ.den
    · have := (power_bits d₁ den').2; omega
    · rw [show ρ.den = 1 by omega, Nat.size_one]; omega
  · by_cases d₁ : 2 ≤ ρ.den
    · obtain ⟨a₁, a₂⟩ := power_bits d₁ den'
      rw [show ρ.num.natAbs = 1 by omega, Nat.size_one]; omega
    · have n₂ : ρ.num = 1 := by have := Rat.num_pos.2 ρ₀; omega
      exact absurd (by rw [← Rat.num_div_den ρ, show ρ.den = 1 by omega, n₂]; norm_num) ρ₁

/-! ## `double_pow` -/

theorem isDouble_least : IsDouble (1 / 2 ^ 300 : ℝ) := by
  rw [one_div, ← zpow_natCast, ← zpow_neg]; exact isDouble_zpow (by norm_num)
theorem isDouble_most : IsDouble (2 ^ 300 : ℝ) := by rw [← zpow_natCast]; exact isDouble_zpow (by norm_num)

/-- The square roots: k of them make the exponent whole. -/
theorem doubleRoots_spec (b : Build) : ∀ (n : ℕ) {x : ℝ} {e : ℚ} {s : ℝ × ℤ}, IsDouble x → 1 / 2 ^ 300 ≤ x → x ≤ 2 ^ 300 →
    b.doubleRoots n x e = some s →
    IsDouble s.1 ∧ 1 / 2 ^ 300 ≤ s.1 ∧ s.1 ≤ 2 ^ 300 ∧ ∃ k ≤ n, s.1 ^ 2 ^ k = x ∧ e * 2 ^ k = s.2 := by
  have whole : ∀ {x : ℝ} {e : ℚ} {s : ℝ × ℤ} {n : ℕ}, IsDouble x → 1 / 2 ^ 300 ≤ x → x ≤ 2 ^ 300 → e.den = 1 → (x, e.num) = s →
      IsDouble s.1 ∧ 1 / 2 ^ 300 ≤ s.1 ∧ s.1 ≤ 2 ^ 300 ∧ ∃ k ≤ n, s.1 ^ 2 ^ k = x ∧ e * 2 ^ k = s.2 := by
    rintro x e s n hx x₀ x₁ he rfl
    refine ⟨hx, x₀, x₁, 0, Nat.zero_le _, by simp, ?_⟩
    rw [pow_zero, mul_one]; exact ((Rat.den_eq_one_iff e).1 he).symm
  intro n
  induction n with
  | zero =>
    intro x e s hx x₀ x₁ h
    unfold Machine.doubleRoots at h
    split_ifs at h with he
    exact whole hx x₀ x₁ he (Option.some.inj h)
  | succ n ih =>
    intro x e s hx x₀ x₁ h
    unfold Machine.doubleRoots at h
    split_ifs at h with he p
    · exact whole hx x₀ x₁ he (Option.some.inj h)
    have dr : IsDouble (b.root x) := by rw [b.root_eq]; exact b.rnd_double _
    have t : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
    have small : (1 : ℝ) / 2 ^ 300 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have r₀ : 1 / 2 ^ 300 ≤ b.root x := by
      rw [b.root_eq, ← b.rnd_eq isDouble_least]
      refine b.rnd_mono (le_sqrt_of_sq_le (le_trans ?_ x₀))
      rw [sq]; exact mul_le_of_le_one_left t.le small
    have r₁ : b.root x ≤ 2 ^ 300 := by
      rw [b.root_eq, ← b.rnd_eq isDouble_most]
      refine b.rnd_mono ((sqrt_le_left (by positivity)).2 (x₁.trans ?_))
      exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
    have sq := exact_product b dr dr hx (r₀.trans (le_abs_self _)) (r₀.trans (le_abs_self _)) (x₀.trans (le_abs_self _))
      (by norm_num) (by norm_num) p
    obtain ⟨a₁, a₂, a₃, k, hk, a₄, a₅⟩ := ih dr r₀ r₁ h
    refine ⟨a₁, a₂, a₃, k + 1, by omega, ?_, ?_⟩
    · rw [pow_succ 2 k, pow_mul, a₄, _root_.sq, sq]
    · rw [← a₅, pow_succ]; ring

/-- Below 1 the power only falls. -/
theorem doublePower_le (b : Build) : ∀ (n : ℕ) {m : ℕ} {x y v : ℝ}, m < 2 ^ n → IsDouble x → IsDouble y → 0 ≤ x → x ≤ 1 → 0 ≤ y →
    y ≤ 1 → b.doublePower n m x y = some v → v ≤ y ∧ (m ≠ 0 → v ≤ x) := by
  have times : ∀ {x y p : ℝ}, IsDouble x → IsDouble y → 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → b.exactTimes x y = some p →
      IsDouble p ∧ 0 ≤ p ∧ p ≤ x ∧ p ≤ y := by
    intro x y p hx hy x₀ x₁ y₀ y₁ h
    unfold Machine.exactTimes at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    refine ⟨b.rnd_double _, b.rnd_nonneg (by positivity), ?_, ?_⟩
    · calc _ ≤ b.rnd x := b.rnd_mono (mul_le_of_le_one_right x₀ y₁)
        _ = x := b.rnd_eq hx
    · calc _ ≤ b.rnd y := b.rnd_mono (mul_le_of_le_one_left y₀ x₁)
        _ = y := b.rnd_eq hy
  intro n
  induction n with
  | zero =>
    intro m x y v hm _ _ _ _ _ _ h
    obtain rfl := Option.some.inj h
    exact ⟨le_rfl, fun k => absurd (by simpa using hm) k⟩
  | succ n ih =>
    intro m x y v hm hx hy x₀ x₁ y₀ y₁ h
    unfold Machine.doublePower at h
    by_cases m₀ : m = 0
    · rw [ite_eq_left m₀] at h
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl, fun k => absurd m₀ k⟩
    rw [ite_eq_right m₀] at h
    obtain ⟨y', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    have key : IsDouble y' ∧ 0 ≤ y' ∧ y' ≤ y ∧ (m % 2 = 1 → y' ≤ x) := by
      split_ifs at h₁ with odd
      · obtain ⟨a, c, d, e⟩ := times hy hx y₀ y₁ x₀ x₁ h₁; exact ⟨a, c, d, fun _ => e⟩
      · obtain rfl := Option.some.inj h₁; exact ⟨hy, y₀, le_rfl, fun k => absurd k odd⟩
    obtain ⟨a₁, a₂, a₃, a₄⟩ := key
    split_ifs at h₂ with last
    · obtain rfl := Option.some.inj h₂
      exact ⟨a₃, fun _ => a₄ (by omega)⟩
    · obtain ⟨x', h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₂
      obtain ⟨c₁, c₂, c₃, -⟩ := times hx hx x₀ x₁ x₀ x₁ h₃
      rw [pow_succ] at hm
      obtain ⟨d₁, d₂⟩ := ih (by omega) c₁ a₁ c₂ (c₃.trans x₁) a₂ (a₃.trans y₁) h₄
      exact ⟨d₁.trans a₃, fun _ => (d₂ last).trans c₃⟩

theorem exactTimes_eq (b : Build) {x y p : ℝ} (hx : IsDouble x) (hy : IsDouble y) (x₀ : 1 / 2 ^ 300 ≤ x) (y₀ : 1 / 2 ^ 300 ≤ y)
    (h : b.exactTimes x y = some p) (p₀ : 1 / 2 ^ 300 ≤ p) : p = x * y := by
  unfold Machine.exactTimes at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  exact (exact_product b hx hy (b.rnd_double _) (x₀.trans (le_abs_self _)) (y₀.trans (le_abs_self _)) (p₀.trans (le_abs_self _))
    (by norm_num) (by norm_num) c).symm

theorem doublePower_spec (b : Build) : ∀ (n : ℕ) {m : ℕ} {x y v : ℝ}, m < 2 ^ n → IsDouble x → IsDouble y →
    0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1 ∨ 1 ≤ x ∧ 1 ≤ y → 1 / 2 ^ 300 ≤ v → b.doublePower n m x y = some v → v = y * x ^ m := by
  have small : (1 : ℝ) / 2 ^ 300 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have t : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
  intro n
  induction n with
  | zero =>
    intro m x y v hm _ _ _ _ h
    obtain rfl := Option.some.inj h
    rw [show m = 0 by simpa using hm, pow_zero, mul_one]
  | succ n ih =>
    intro m x y v hm hx hy side v₀ h
    -- in both cases the factors are in the range where a product is checked
    have fall : 0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1 → v ≤ y ∧ (m ≠ 0 → v ≤ x) := fun ⟨p, q, r, s⟩ =>
      doublePower_le b (n + 1) hm hx hy p.le q r.le s h
    unfold Machine.doublePower at h
    by_cases m₀ : m = 0
    · rw [ite_eq_left m₀] at h
      obtain rfl := Option.some.inj h
      rw [m₀, pow_zero, mul_one]
    rw [ite_eq_right m₀] at h
    rw [pow_succ] at hm
    have x₀ : 1 / 2 ^ 300 ≤ x := by
      rcases side with s | s
      · exact v₀.trans ((fall s).2 m₀)
      · exact small.trans s.1
    have y₀ : 1 / 2 ^ 300 ≤ y := by
      rcases side with s | s
      · exact v₀.trans (fall s).1
      · exact small.trans s.2
    obtain ⟨y', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    -- a rounded product keeps its side of 1
    have times : ∀ {c d p : ℝ}, (0 < c ∧ c ≤ 1 ∧ 0 < d ∧ d ≤ 1 ∨ 1 ≤ c ∧ 1 ≤ d) → b.exactTimes c d = some p →
        IsDouble p ∧ 0 ≤ p ∧ (c ≤ 1 → d ≤ 1 → p ≤ 1) ∧ (1 ≤ c → 1 ≤ d → 1 ≤ p) := by
      intro c d p s k
      unfold Machine.exactTimes at k
      split_ifs at k
      obtain rfl := Option.some.inj k
      have one : IsDouble (1 : ℝ) := isDouble_one
      have c₀ : 0 < c := by rcases s with s | s <;> linarith [s.1]
      have d₀ : 0 < d := by rcases s with s | s; exacts [s.2.2.1, by linarith [s.2]]
      refine ⟨b.rnd_double _, b.rnd_nonneg (by positivity), fun c₁ d₁ => ?_, fun c₁ d₁ => ?_⟩
      · rw [← b.rnd_eq one]; exact b.rnd_mono ((mul_le_of_le_one_left d₀.le c₁).trans d₁)
      · rw [← b.rnd_eq one]; exact b.rnd_mono (one_le_mul_of_one_le_of_one_le c₁ d₁)
    have flip : 0 < y ∧ y ≤ 1 ∧ 0 < x ∧ x ≤ 1 ∨ 1 ≤ y ∧ 1 ≤ x := side.imp (fun s => ⟨s.2.2.1, s.2.2.2, s.1, s.2.1⟩) And.symm
    have twice : 0 < x ∧ x ≤ 1 ∧ 0 < x ∧ x ≤ 1 ∨ 1 ≤ x ∧ 1 ≤ x := side.imp (fun s => ⟨s.1, s.2.1, s.1, s.2.1⟩) (fun s => ⟨s.1, s.1⟩)
    have dy' : IsDouble y' ∧ 0 ≤ y' ∧ (y ≤ 1 → x ≤ 1 → y' ≤ 1) ∧ (1 ≤ y → 1 ≤ x → 1 ≤ y') := by
      split_ifs at h₁ with odd
      · exact times flip h₁
      · obtain rfl := Option.some.inj h₁
        exact ⟨hy, t.le.trans y₀, fun k _ => k, fun k _ => k⟩
    obtain ⟨a₁, a₂, a₃, a₄⟩ := dy'
    have first : 1 / 2 ^ 300 ≤ y' → y' = y * x ^ (m % 2) := by
      intro k
      split_ifs at h₁ with odd
      · rw [odd, pow_one]; exact exactTimes_eq b hy hx y₀ x₀ h₁ k
      · obtain rfl := Option.some.inj h₁
        rw [show m % 2 = 0 by omega, pow_zero, mul_one]
    split_ifs at h₂ with last
    · obtain rfl := Option.some.inj h₂
      rw [first v₀]; congr 2; omega
    · obtain ⟨x', h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₂
      obtain ⟨c₁, c₂, c₃, c₄⟩ := times twice h₃
      have big : 1 / 2 ^ 300 ≤ y' ∧ 1 / 2 ^ 300 ≤ x' := by
        rcases side with ⟨-, s₁, -, s₂⟩ | ⟨s₁, s₂⟩
        · obtain ⟨d₁, d₂⟩ := doublePower_le b n (by omega) c₁ a₁ c₂ (c₃ s₁ s₁) a₂ (a₃ s₂ s₁) h₄
          exact ⟨v₀.trans d₁, v₀.trans (d₂ last)⟩
        · exact ⟨small.trans (a₄ s₂ s₁), small.trans (c₄ s₁ s₁)⟩
      have e := ih (m := m / 2) (by omega) c₁ a₁ (side.imp
        (fun s => ⟨lt_of_lt_of_le t big.2, c₃ s.2.1 s.2.1, lt_of_lt_of_le t big.1, a₃ s.2.2.2 s.2.1⟩)
        (fun s => ⟨c₄ s.1 s.1, a₄ s.2 s.1⟩)) v₀ h₄
      rw [e, first big.1, exactTimes_eq b hx hx x₀ x₀ h₃ big.2, ← sq, ← pow_mul, mul_assoc, ← pow_add]
      congr 2; omega

/-- The loop's value is a double of the sign of its factors. -/
theorem doublePower_double (b : Build) : ∀ (n : ℕ) {m : ℕ} {x y v : ℝ}, IsDouble x → IsDouble y → b.doublePower n m x y = some v →
    IsDouble v := by
  have times : ∀ {x y p : ℝ}, b.exactTimes x y = some p → IsDouble p := by
    intro x y p h
    unfold Machine.exactTimes at h
    split_ifs at h
    obtain rfl := Option.some.inj h; exact b.rnd_double _
  intro n
  induction n with
  | zero => intro m x y v _ hy h; obtain rfl := Option.some.inj h; exact hy
  | succ n ih =>
    intro m x y v hx hy h
    unfold Machine.doublePower at h
    split_ifs at h with m₀ odd last last
    · obtain rfl := Option.some.inj h; exact hy
    all_goals obtain ⟨y', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    · obtain rfl := Option.some.inj h₂; exact times h₁
    · obtain ⟨x', h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₂; exact ih (times h₃) (times h₁) h₄
    · obtain rfl := Option.some.inj h₂; obtain rfl := Option.some.inj h₁; exact hy
    · obtain ⟨x', h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₂; obtain rfl := Option.some.inj h₁; exact ih (times h₃) hy h₄

theorem doublePower_nonneg (b : Build) : ∀ (n : ℕ) {m : ℕ} {x y v : ℝ}, 0 ≤ x → 0 ≤ y → b.doublePower n m x y = some v → 0 ≤ v := by
  have times : ∀ {x y p : ℝ}, 0 ≤ x → 0 ≤ y → b.exactTimes x y = some p → 0 ≤ p := by
    intro x y p hx hy h
    unfold Machine.exactTimes at h
    split_ifs at h
    obtain rfl := Option.some.inj h; exact b.rnd_nonneg (by positivity)
  intro n
  induction n with
  | zero => intro m x y v _ hy h; obtain rfl := Option.some.inj h; exact hy
  | succ n ih =>
    intro m x y v hx hy h
    unfold Machine.doublePower at h
    split_ifs at h with m₀ odd last last
    · obtain rfl := Option.some.inj h; exact hy
    all_goals obtain ⟨y', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    · obtain rfl := Option.some.inj h₂; exact times hy hx h₁
    · obtain ⟨x', h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₂; exact ih (times hx hx h₃) (times hy hx h₁) h₄
    · obtain rfl := Option.some.inj h₂; obtain rfl := Option.some.inj h₁; exact hy
    · obtain ⟨x', h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₂; obtain rfl := Option.some.inj h₁; exact ih (times hx hx h₃) hy h₄

set_option exponentiation.threshold 700 in
/-- **What `double_pow` answers** is the integer path's exact result, which holds 32 limbs or more (`pow_limbs`). -/
theorem pow_known (b : Build) {o : Out} {x e : ℚ} (hx : IsDouble (x : ℝ)) {v : ℝ} (h : b.doublePow (x : ℝ) e = some v)
    {PL : ℕ} (hPL : 32 ≤ PL) (Mag bits bitsE KMax W : ℕ) (quick : ℕ → Quick) :
    (powCall x e Mag bits bitsE KMax PL W quick).tableEntry o 0 = some (o.correct v) := by
  unfold Machine.doublePow at h
  split_ifs at h with c
  obtain ⟨x₀, ⟨x₁, x₂⟩, e₁⟩ := c
  rw [abs_of_pos x₀] at x₁ x₂
  obtain ⟨⟨r, m⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨dr, r₁, r₂, k, hk, pw, em⟩ := doubleRoots_spec b 10 hx x₁ x₂ h₁
  obtain ⟨s, h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₂
  obtain ⟨y, h₅, h₆⟩ := Option.bind_eq_some_iff.1 h₄
  dsimp only at dr r₁ r₂ pw em h₃ h₅
  have t : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
  have r₀ : 0 < r := lt_of_lt_of_le t r₁
  -- the base of the power, r or its reciprocal
  have base : IsDouble s ∧ 0 < s ∧ s ^ m.natAbs = r ^ m := by
    split_ifs at h₃ with neg p
    · obtain rfl := Option.some.inj h₃
      have i₀ : 1 / 2 ^ 300 ≤ b.rnd (1 / r) := by
        rw [← b.rnd_eq isDouble_least]; exact b.rnd_mono (one_div_le_one_div_of_le r₀ r₂)
      have one : (1 : ℝ) / 2 ^ 0 ≤ |1| := by norm_num
      have inv := exact_product b (b.rnd_double _) dr isDouble_one (i₀.trans (le_abs_self _)) (r₁.trans (le_abs_self _)) one
        (by norm_num) (by norm_num) p
      refine ⟨b.rnd_double _, lt_of_lt_of_le t i₀, ?_⟩
      rw [eq_inv_of_mul_eq_one_left inv, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
    · obtain rfl := Option.some.inj h₃
      refine ⟨dr, r₀, ?_⟩
      rw [← zpow_natCast]; congr 1; omega
  obtain ⟨ds, s₀, sm⟩ := base
  split_ifs at h₆ with rg
  obtain rfl := Option.some.inj h₆
  -- the whole exponent
  have m₁ : m.natAbs ≤ 2 ^ 20 := by
    have a : |(m : ℚ)| ≤ 1024 * 2 ^ 10 := by
      rw [← em, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ k)]
      exact mul_le_mul e₁ (pow_le_pow_right₀ (by norm_num) hk) (by positivity) (by norm_num)
    have : ((m.natAbs : ℕ) : ℚ) ≤ ((2 ^ 20 : ℕ) : ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]; norm_num at a ⊢; exact a
    exact_mod_cast this
  have y₀ : 0 < y := by
    refine lt_of_le_of_ne (doublePower_nonneg b 21 s₀.le zero_le_one h₅) fun h => ?_
    have := rg.1; rw [← h, abs_zero] at this; linarith
  unfold ExactRange at rg
  rw [abs_of_pos y₀] at rg
  have val : y = r ^ m := by
    rw [← sm, ← one_mul (s ^ _)]
    refine doublePower_spec b 21 (lt_of_le_of_lt m₁ (by norm_num)) ds isDouble_one ?_ rg.1 h₅
    rcases le_total s 1 with h | h
    · exact .inl ⟨s₀, h, one_pos, le_rfl⟩
    · exact .inr ⟨h, le_rfl⟩
  have dy : IsDouble y := doublePower_double b 21 ds isDouble_one h₅
  -- the same with e's own denominator
  obtain ⟨q, hq⟩ := dr.rat
  have q₀ : 0 < q := by rw [← hq] at r₀; exact_mod_cast r₀
  have ed : e = (m : ℚ) / ((2 ^ k : ℤ) : ℚ) := by push_cast; rw [← em]; field_simp
  obtain ⟨u, hu⟩ : e.den ∣ 2 ^ k := by have := Rat.den_dvd m (2 ^ k); rw [Rat.divInt_eq_div, ← ed] at this; exact_mod_cast this
  have num : m = e.num * u := by
    have a : (m : ℚ) = e.num * u := by
      have n := Rat.num_div_den e
      have d₀ : (e.den : ℚ) ≠ 0 := by exact_mod_cast e.den_nz
      have hu' : (2 : ℚ) ^ k = e.den * u := by exact_mod_cast hu
      rw [← em, hu', ← mul_assoc]; congr 1
      rw [mul_comm]; exact Rat.den_mul_eq_num e
    exact_mod_cast a
  have u₀ : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hu; exact absurd hu (by positivity)
  have xq : x = (q ^ u) ^ e.den := by
    have : (x : ℝ) = (((q ^ u) ^ e.den : ℚ) : ℝ) := by rw [← pw, ← hq, ← pow_mul, mul_comm u, ← hu]; push_cast; rfl
    exact_mod_cast this
  have yq : y = ((q ^ m : ℚ) : ℝ) := by rw [val, ← hq]; push_cast; rfl
  have sizes : q ^ u ≠ 1 → e.num.natAbs * ((q ^ u).num.natAbs.size + (q ^ u).den.size) ≤ 64 * PL - 8 := by
    intro ne
    refine le_trans ?_ (show 2040 ≤ 64 * PL - 8 by omega)
    have qm : q ^ m = (q ^ u) ^ e.num := by rw [num, mul_comm, zpow_mul, zpow_natCast]
    rcases Int.natAbs_eq e.num with sg | sg
    · have p : (q ^ u) ^ e.num.natAbs = q ^ m := by rw [qm, ← zpow_natCast, ← sg]
      exact power_sizes (by positivity) ne (by rw [p, ← yq]; exact dy) (by rw [p, ← yq]; exact rg.1) (by rw [p, ← yq]; exact rg.2)
    · have p : ((q ^ u)⁻¹) ^ e.num.natAbs = q ^ m := by rw [qm, inv_pow, ← zpow_natCast, ← zpow_neg, ← sg]
      have z := power_sizes (ρ := (q ^ u)⁻¹) (by positivity) (by simpa using ne) (by rw [p, ← yq]; exact dy)
        (by rw [p, ← yq]; exact rg.1) (by rw [p, ← yq]; exact rg.2)
      have pos : 0 < q ^ u := by positivity
      have n₁ := Rat.num_pos.2 pos
      rw [Rat.num_inv, Rat.den_inv, ite_eq_right n₁.ne', Int.sign_eq_one_of_pos n₁, one_mul, Int.natAbs_natCast] at z
      rwa [add_comm] at z
  have den₁ : e.den ≤ 2 ^ 10 := (Nat.le_of_dvd (by positivity) ⟨u, hu⟩).trans (Nat.pow_le_pow_right (by norm_num) hk)
  have num₁ : e.num.natAbs ≤ 2 ^ 20 := by
    refine le_trans ?_ m₁
    rw [num, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right _ u₀
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (exactPow_isSome (PL := PL) (e := e) (by positivity) xq
    (Nat.size_le.2 (lt_of_le_of_lt den₁ (by norm_num))) (Nat.size_le.2 (lt_of_le_of_lt num₁ (by norm_num))) sizes)
  have wy : (w : ℝ) = y := by
    rw [← exactPow_spec (by exact_mod_cast x₀) hw, val, ← exp_log (zpow_pos r₀ m), log_zpow, ← pw, log_pow]
    congr 1
    have : (e : ℝ) * 2 ^ k = m := by exact_mod_cast em
    push_cast; rw [← mul_assoc, this]
  rw [Call.tableEntry_exact (c := powCall x e Mag bits bitsE KMax PL W quick) hw, wy]

end Libq
