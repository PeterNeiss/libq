module

public import Libq.DDTrigFull
public import Libq.Exp

/-!
# exp of the double-double tier

`exp_reduce`, `lean::exp_value` and `full::exp_value` (include/q/math/detail/dd.hpp) for |x| ≤ 700: with
x = k·ln 2/4096 + r and k = 4096m + 64i + j, e^x = 2^m · 2^(i/64) · 2^(j/4096) · e^r. In every build the values lie
within the kernels' bounds.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- The parts of ln 2/4096, and `inv_ln2_by_4096`. -/
def lnPart : ℕ → ℚ
  | 0 => 0x58b90bfb / 2 ^ 43
  | 1 => 0x3a39ef35 / 2 ^ 73
  | 2 => 0x1e4f1d9cc01f97 / 2 ^ 127
  | _ => 0
def invLn4096 : ℚ := 0x171547652b82fe / 2 ^ 40

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `exp_reduce`. -/
def ddExpSteps (x : DD α) : ℤ := b.nint (b.rnd (x.hi * (invLn4096 : α)))
def ddExpRest (x : DD α) : DD α :=
  b.ddReduce x (b.ddExpSteps x) (lnPart 0 : α) (lnPart 1 : α) (lnPart 2 : α) (lnPart 3 : α)
def ddExpTable (k : ℤ) : DD α := b.ddMul (b.expTable (k / 64 % 64).toNat) (b.expTable' (k % 64).toNat)

/-- The coefficients 1/k!. -/
def expCoef (k : ℕ) : α := b.rnd (1 / k.factorial)

/-- `lean::exp_value` before its last scaling, and `full::exp_value`. -/
def leanExpCore (r t : DD α) : DD α :=
  let tp := b.rnd (b.rnd (r.hi * r.hi) * b.horner b.expCoef r.hi 4 2 + r.lo)
  let p := b.twoProd t.hi r.hi
  let s := b.fastTwoSum t.hi p.hi
  b.fastTwoSum s.hi (b.rnd (t.hi * tp + b.rnd (t.lo * r.hi + b.rnd (s.lo + b.rnd (p.lo + t.lo)))))
def fullExpm (r : DD α) : DD α :=
  let p := b.ddAddBigOne (b.ddInv 6) (b.rnd (r.hi * b.horner b.expCoef r.hi 4 4))
  let p := b.ddAddBig (b.ddInv 2) (b.ddMul r p)
  b.ddAddBig r (b.ddMul (b.ddSqr r) p)
def fullExpCore (r t : DD α) : DD α := b.ddAddBig t (b.ddMul t (b.fullExpm r))

/-- With the table as an argument: `Check.lean` computes it once. -/
def expOf (core : DD α → DD α → DD α) (table : ℤ → DD α) (x : DD α) : DD α :=
  let k := b.ddExpSteps x
  b.ddScale (core (b.ddExpRest x) (table k)) (k / 4096)
def leanExp : DD α → DD α := b.expOf b.leanExpCore b.ddExpTable
def fullExp : DD α → DD α := b.expOf b.fullExpCore b.ddExpTable

/-- `exp_rel(x)`. -/
def ddExpRel (Rel Red x : α) : α := if Red = 0 then Rel else b.rnd (Rel + b.prod 31 Red (max 1 |x|))

/-- `exp_rel(x)·v + tiny`: the lean set's relative bound is one constant (`Red` 0), the full one grows with |x|. -/
def ddExpBound (Rel Red x v : α) : α :=
  b.rnd (b.prod 32 (if Red = 0 then Rel else b.rnd (Rel + b.prod 31 Red (max 1 |x|))) v + 1 / 2 ^ 500)

end Machine

/-! ## The reduction -/

theorem ln2Q_parts : |(ln2Q 160 : ℚ) / 2 ^ 160 / 4096 - (lnPart 0 + lnPart 1 + lnPart 2 + lnPart 3)| ≤ 1 / 2 ^ 127 := by
  decide +kernel

theorem ln_parts : Parts (lnPart 0 : ℚ) (lnPart 1 : ℚ) (lnPart 2 : ℚ) (lnPart 3 : ℚ) (log 2 / 4096) (1.001 / 2 ^ 127) := by
  have h₁ := log_two_gt_d9
  have h₂ := log_two_lt_d9
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [lnPart]; linarith
  · norm_num [lnPart]; linarith
  · norm_num [lnPart]
  · norm_num [lnPart]
  · norm_num [lnPart]
  · norm_num [lnPart]
  · have e' : |((ln2Q 160 : ℤ) : ℝ) / 2 ^ 160 / 4096 - ((lnPart 0 : ℚ) + (lnPart 1 : ℚ) + (lnPart 2 : ℚ) + (lnPart 3 : ℚ))|
        ≤ 1 / 2 ^ 127 := by have := (Rat.cast_le (K := ℝ)).2 ln2Q_parts; push_cast at this; exact this
    have p := ln2Q_err (W := 160) (by norm_num)
    have P : (0 : ℝ) < 2 ^ 160 := by positivity
    have q : |log 2 / 4096 - ((ln2Q 160 : ℤ) : ℝ) / 2 ^ 160 / 4096| ≤ 1 / 2 ^ 160 := by
      have : log 2 / 4096 - ((ln2Q 160 : ℤ) : ℝ) / 2 ^ 160 / 4096 = -(((ln2Q 160 : ℤ) : ℝ) - log 2 * 2 ^ 160) / 2 ^ 160 / 4096 := by
        field_simp; ring
      rw [this, abs_div, abs_div, abs_neg, abs_of_pos P, abs_of_pos (by norm_num : (0 : ℝ) < 4096)]
      calc _ ≤ 1 / (2 : ℝ) ^ 160 / 4096 := by gcongr
        _ ≤ _ := by norm_num
    calc _ = |(log 2 / 4096 - ((ln2Q 160 : ℤ) : ℝ) / 2 ^ 160 / 4096) + (((ln2Q 160 : ℤ) : ℝ) / 2 ^ 160 / 4096
          - ((lnPart 0 : ℚ) + (lnPart 1 : ℚ) + (lnPart 2 : ℚ) + (lnPart 3 : ℚ)))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / 2 ^ 160 + 1 / 2 ^ 127 := add_le_add q e'
      _ ≤ _ := by norm_num
  · refine le_trans ?_ (div_le_div_of_nonneg_right (by linarith : (0.6931 : ℝ) / 4096 ≤ log 2 / 4096) (by norm_num))
    norm_num

/-- **The reduced argument**: within `3.02·U²·max(1, |x|)` of x − k·ln 2/4096. -/
theorem expRest_dd (b : Build) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 701) :
    (b.ddExpRest x).Ok ∧ |(b.ddExpRest x).val - (x.val - b.ddExpSteps x * (log 2 / 4096))| ≤ 3.02 / 2 ^ 106 * max 1 |x.hi|
      ∧ |(b.ddExpRest x).hi| ≤ 8.4619e-5 ∧ |(b.ddExpRest x).val| ≤ 8.4619e-5 ∧ |b.ddExpSteps x| ≤ 4142500 := by
  have h₁ := log_two_gt_d9
  have h₂ := log_two_lt_d9
  have C₀ : 0 < log 2 / 4096 := by linarith
  have hU := U_val
  have inv : |((invLn4096 : ℚ) : ℝ) * (log 2 / 4096) - 1| ≤ 2 * U := by
    have near := log_two_near
    have hε : (2 : ℝ) ^ (-86 : ℤ) = 1 / 77371252455336267181195264 := by norm_num
    rw [hε] at near
    obtain ⟨n₁, n₂⟩ := abs_le.1 near
    rw [hU, abs_le]
    norm_num [invLn4096, ln2Hi, ln2Lo] at *
    constructor <;> linarith
  have q := b.quotient_near (X := x.hi) C₀ inv
  change |x.hi - ((b.ddExpSteps x : ℤ) : ℝ) * (log 2 / 4096)| ≤ _ at q
  set k := b.ddExpSteps x with hk
  change |x.hi - (k : ℝ) * (log 2 / 4096)| ≤ 1 / 2 * (log 2 / 4096) + 4 * U * ((|(k : ℝ)| + 1 / 2) * (log 2 / 4096)) at q
  have m₁ := le_max_left 1 |x.hi|
  have m₂ := le_max_right 1 |x.hi|
  have K : |(k : ℝ)| ≤ 5909.4 * |x.hi| + 0.501 := by
    have s := abs_sub_abs_le_abs_sub ((k : ℝ) * (log 2 / 4096)) x.hi
    rw [abs_sub_comm, abs_mul, abs_of_pos C₀] at s
    have : |(k : ℝ)| * (log 2 / 4096) ≤ |x.hi| + 1 / 2 * (log 2 / 4096) + 4 * U * ((|(k : ℝ)| + 1 / 2) * (log 2 / 4096)) := by
      linarith
    have n := abs_nonneg (k : ℝ)
    rw [hU] at this
    by_contra hc
    push Not at hc
    have : 0.693147 / 4096 * (0.9999999999999 * |(k : ℝ)| - 0.50000000001) ≤ |x.hi| := by
      refine le_trans ?_ (by nlinarith : log 2 / 4096 * (0.9999999999999 * |(k : ℝ)| - 0.50000000001) ≤ |x.hi|)
      have : 0 ≤ 0.9999999999999 * |(k : ℝ)| - 0.50000000001 := by linarith [abs_nonneg x.hi]
      gcongr; linarith
    linarith [abs_nonneg x.hi]
  have K' : |k| ≤ 4142500 := by
    have : |(k : ℝ)| ≤ 4142500 := by linarith
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have K'' : |(k : ℝ)| ≤ 4142500 := by rw [← Int.cast_abs]; exact_mod_cast K'
  have d₀ : IsDouble ((k : ℝ) * (lnPart 0 : ℚ)) := by
    have := short_double (k := k) (m := 0x58b90bfb) (e := -43)
      (by rw [abs_of_pos (by norm_num : (0 : ℤ) < 0x58b90bfb)]; omega) (by norm_num)
    convert this using 2; norm_num [lnPart]
  have d₁ : IsDouble ((k : ℝ) * (lnPart 1 : ℚ)) := by
    have := short_double (k := k) (m := 0x3a39ef35) (e := -73)
      (by rw [abs_of_pos (by norm_num : (0 : ℤ) < 0x3a39ef35)]; omega) (by norm_num)
    convert this using 2; norm_num [lnPart]
  -- the last part's product rounds, far below
  obtain ⟨r₁, r₂⟩ := b.ddReduce_err hx ln_parts q d₀ d₁ (δ := U * |(k : ℝ) * (lnPart 2 : ℚ)| + η) (b.rnd_err _) le_rfl
  have e : |(b.ddExpRest x).val - (x.val - k * (log 2 / 4096))| ≤ 3.02 / 2 ^ 106 * max 1 |x.hi| := by
    refine r₂.trans ?_
    have p₂ : |(k : ℝ) * (lnPart 2 : ℚ)| ≤ 5910 * max 1 |x.hi| * (5.1 / 2 ^ 76) := by
      rw [abs_mul]
      have : |((lnPart 2 : ℚ) : ℝ)| ≤ 5.1 / 2 ^ 76 := by norm_num [lnPart, abs_le]
      have : |(k : ℝ)| ≤ 5910 * max 1 |x.hi| := by linarith
      gcongr
    have p₃ : |(k : ℝ)| * (1.001 / 2 ^ 127) ≤ (5910 * max 1 |x.hi|) * (1.001 / 2 ^ 127) := by gcongr; linarith
    have hη := η_le_200
    have hη₀ := η_pos
    have t : (1 : ℝ) / 2 ^ 200 ≤ 1e-6 / 2 ^ 106 * max 1 |x.hi| := by
      calc (1 : ℝ) / 2 ^ 200 ≤ 1e-6 / 2 ^ 106 * 1 := by norm_num
        _ ≤ _ := by gcongr
    rw [UU_val, hU]
    linarith
  have bound : 3.02 / 2 ^ 106 * max 1 |x.hi| ≤ 1e-25 := by
    calc _ ≤ 3.02 / 2 ^ 106 * (701 : ℝ) := by gcongr; exact max_le (by norm_num) hx'
      _ ≤ _ := by norm_num
  have θ : |x.val - k * (log 2 / 4096)| ≤ 8.4614e-5 := by
    have e : x.val - k * (log 2 / 4096) = (x.hi - k * (log 2 / 4096)) + x.lo := by unfold DD.val; ring
    have s := hx.small
    have K₂ : (|(k : ℝ)| + 1 / 2) * (log 2 / 4096) ≤ 4142501 * (0.69315 / 4096) :=
      mul_le_mul (by linarith) (by linarith) C₀.le (by norm_num)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hU] at q s; linarith
  have v := abs_sub_abs_le_abs_sub (b.ddExpRest x).val (x.val - k * (log 2 / 4096))
  have w := r₁.hi_le
  change |(b.ddExpRest x).hi| ≤ _ * |(b.ddExpRest x).val| at w
  rw [hU] at w
  exact ⟨r₁, e, by linarith [abs_nonneg (b.ddExpRest x).val], by linarith, K'⟩

/-! ## The table -/

/-- The two table entries' product: a power of 2 in [1, 2), within `16.1·U²` relatively, and what is left of k. -/
theorem expTable_dd (b : Build) (k : ℤ) : ∃ τ : ℝ, 1 ≤ τ ∧ τ ≤ 2 ∧ (b.ddExpTable k).Ok
    ∧ |(b.ddExpTable k).val - τ| ≤ 16.1 / 2 ^ 106 * τ ∧ exp (k * (log 2 / 4096)) = τ * 2 ^ (k / 4096) := by
  set i := (k / 64 % 64).toNat with hi
  set j := (k % 64).toNat with hj
  have i₁ : (i : ℤ) = k / 64 % 64 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have j₁ : (j : ℤ) = k % 64 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have i₂ : i ≤ 63 := by omega
  have j₂ : j ≤ 63 := by omega
  have split : k = 4096 * (k / 4096) + 64 * i + j := by omega
  obtain ⟨a₁, a₂, a₃⟩ := root_near b (k := 6) (j := i) (by norm_num; omega)
  obtain ⟨c₁, c₂, c₃⟩ := root_near b (k := 12) (j := j) (by norm_num; omega)
  set A := exp ((i : ℝ) / 2 ^ 6 * log 2)
  set C := exp ((j : ℝ) / 2 ^ 12 * log 2)
  have l := log_pos (by norm_num : (1 : ℝ) < 2)
  have AC : A * C = exp (((64 * i + j : ℕ) : ℝ) * (log 2 / 4096)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have size : A * C ≤ 2 := by
    rw [AC]
    have : ((64 * i + j : ℕ) : ℝ) ≤ 4096 := by exact_mod_cast (by omega : 64 * i + j ≤ 4096)
    calc _ ≤ exp (4096 * (log 2 / 4096)) := by gcongr
      _ = 2 := by rw [mul_div_cancel₀ _ (by norm_num), exp_log (by norm_num)]
  obtain ⟨o₁, o₂⟩ := b.ddMul_err a₁.ok c₁.ok
  refine ⟨A * C, by nlinarith, size, o₁, ?_, ?_⟩
  · have e₁ := a₁.err
    have e₂ := c₁.err
    change |(b.expTable i).val - A| ≤ _ at e₁
    change |(b.expTable' j).val - C| ≤ _ at e₂
    change |(b.ddExpTable k).val - _| ≤ _ at o₂
    have h₁ := a₁.hi_le (V := A) (by rw [abs_of_pos (exp_pos _)])
    have h₂ := c₁.hi_le (V := C) (by rw [abs_of_pos (exp_pos _)])
    have P : |(b.ofFixed (rootTwo 6 i) 136).hi| * |(b.ofFixed (rootTwo 12 j) 136).hi| ≤ 1.00001 * (A * C) := by
      have u₁ : |(b.ofFixed (rootTwo 6 i) 136).hi| ≤ 1.000002 * A := h₁.trans (by norm_num; linarith)
      have u₂ : |(b.ofFixed (rootTwo 12 j) 136).hi| ≤ 1.000002 * C := h₂.trans (by norm_num; linarith)
      calc _ ≤ (1.000002 * A) * (1.000002 * C) := by gcongr
        _ = 1.000004000004 * (A * C) := by ring
        _ ≤ _ := by gcongr; norm_num
    have m₁ := abs_mul_le e₁ (by rw [abs_of_pos (exp_pos _)] : |C| ≤ C)
    have m₂ := abs_mul_le (by rw [abs_of_pos (exp_pos _)] : |A| ≤ A) e₂
    have m₃ := abs_mul_le e₁ e₂
    have hη := η_le_200
    have hη₀ := η_pos
    have e : (b.ddExpTable k).val - A * C = ((b.ddExpTable k).val - (b.expTable i).val * (b.expTable' j).val)
        + ((b.expTable i).val - A) * C + A * ((b.expTable' j).val - C) + ((b.expTable i).val - A) * ((b.expTable' j).val - C) := by
      ring
    have AC₁ : A + C ≤ A * C + 1 := by nlinarith
    have AC₂ : 1 ≤ A * C := by nlinarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [UU_val] at o₂
    change |(b.ddExpTable k).val - (b.expTable i).val * (b.expTable' j).val| ≤ _ at o₂
    generalize A * C = Q at *
    norm_num at *; linarith
  · have : (k : ℝ) * (log 2 / 4096) = ((64 * i + j : ℕ) : ℝ) * (log 2 / 4096) + ((k / 4096 : ℤ) : ℝ) * log 2 := by
      have : (k : ℝ) = 4096 * ((k / 4096 : ℤ) : ℝ) + 64 * i + j := by exact_mod_cast split
      rw [this]; push_cast; ring
    rw [this, exp_add, exp_int_mul_log_two, AC]

/-! ## The series -/

def expA (k : ℕ) : ℚ := 1 / k.factorial
/-- What the reduced argument's high part is bounded by. -/
def rExpDD : ℚ := 8462 / 100000000

theorem expCoef_err (b : Build) {k : ℕ} (hk : k < 10) :
    |b.expCoef k - (expA k : ℚ)| ≤ (coefErr k.factorial : ℚ) * |((expA k : ℚ) : ℝ)| := by
  have h := coef_err b 0 (Nat.factorial_pos k) (lt_of_le_of_lt (Nat.factorial_le (by omega : k ≤ 19)) (by decide +kernel))
  rw [pow_zero] at h
  unfold expA Machine.expCoef; push_cast; exact h

theorem expTail_dd (b : Build) {z : ℝ} (hz : |z| ≤ (rExpDD : ℚ)) :
    (|polyFrom (fun k => ((expA k : ℚ) : ℝ)) z 4 2| ≤ 0.50002
      ∧ |b.horner b.expCoef z 4 2 - polyFrom (fun k => ((expA k : ℚ) : ℝ)) z 4 2| ≤ 0.50005 * U)
    ∧ (|polyFrom (fun k => ((expA k : ℚ) : ℝ)) z 4 4| ≤ 0.041668
      ∧ |b.horner b.expCoef z 4 4 - polyFrom (fun k => ((expA k : ℚ) : ℝ)) z 4 4| ≤ 0.083336 * U) := by
  have hR : (0 : ℚ) ≤ rExpDD := by unfold rExpDD; norm_num
  have h := fun j => horner_err b (c := b.expCoef) (a := expA) (e := fun k => coefErr k.factorial) hR le_rfl
    (fun k => coefErr_nonneg _) hz (z' := z) (by simp) 4 j
  have h₁ := h 2 fun i hi => expCoef_err b (by omega)
  have h₃ := h 4 fun i hi => expCoef_err b (by omega)
  have v₁ : (hornerBound expA (fun k => coefErr k.factorial) rExpDD 0 4 2).1 ≤ 50002 / 100000
      ∧ (hornerBound expA (fun k => coefErr k.factorial) rExpDD 0 4 2).2 ≤ 50005 / 100000 * u := by decide +kernel
  have v₃ : (hornerBound expA (fun k => coefErr k.factorial) rExpDD 0 4 4).1 ≤ 41668 / 1000000
      ∧ (hornerBound expA (fun k => coefErr k.factorial) rExpDD 0 4 4).2 ≤ 83336 / 1000000 * u := by decide +kernel
  have cast := fun {x y : ℚ} (h : x ≤ y) => (Rat.cast_le (K := ℝ)).2 h
  have w₁ := cast v₁.1; have w₂ := cast v₁.2; have w₃ := cast v₃.1; have w₄ := cast v₃.2
  rw [Rat.cast_mul, u_cast] at w₂ w₄
  exact ⟨⟨h₁.1.trans (w₁.trans (by norm_num)), h₁.2.trans (w₂.trans (by norm_num))⟩,
    ⟨h₃.1.trans (w₃.trans (by norm_num)), h₃.2.trans (w₄.trans (by norm_num))⟩⟩

theorem exp_add_small {p l : ℝ} (hp : |p| ≤ 1 / 1000) (hl : |l| ≤ 1 / 1000) :
    |exp (p + l) - (exp p + l)| ≤ |l| * (1.001 * |p| + 1.002 * |l|) := by
  have h₁ := abs_exp_sub_one_sub_id_le (x := l) (by linarith)
  have h₂ := abs_exp_sub_one_le hp
  have h₃ : |exp p| ≤ 1.002 := by
    have : |exp p| ≤ |exp p - 1| + 1 := by
      calc |exp p| = |(exp p - 1) + 1| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_one])
    linarith
  have e : exp (p + l) - (exp p + l) = exp p * (exp l - 1 - l) + l * (exp p - 1) := by rw [exp_add]; ring
  have m₁ := abs_mul_le h₃ h₁
  have m₂ := abs_mul_le (le_refl |l|) h₂
  rw [← sq_abs] at m₁
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## The lean kernel -/

/-- The lean kernel's e^r − 1 − r.hi, in double. -/
theorem leanTail_err (b : Build) {r : DD ℝ} (hr : r.Ok) (hr' : |r.hi| ≤ 8.4619e-5) :
    |b.rnd (b.rnd (r.hi * r.hi) * b.horner b.expCoef r.hi 4 2 + r.lo) - (exp r.val - 1 - r.hi)| ≤ 1.8e-8 * U
      ∧ |b.rnd (b.rnd (r.hi * r.hi) * b.horner b.expCoef r.hi 4 2 + r.lo)| ≤ 3.59e-9 := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have rv : ((rExpDD : ℚ) : ℝ) = 8.462e-5 := by norm_num [rExpDD]
  obtain ⟨⟨g₁, g₂⟩, -⟩ := expTail_dd b (z := r.hi) (by rw [rv]; linarith)
  have hl := hr.small
  set p := r.hi with hp
  set l := r.lo with hl'
  set g := b.horner b.expCoef p 4 2
  set G := polyFrom (fun k => ((expA k : ℚ) : ℝ)) p 4 2 with hG
  have P := abs_nonneg p
  have pp := abs_mul_le hr' hr'
  have c₁ := b.rnd_err (p * p)
  set c := b.rnd (p * p)
  have g₃ : |g| ≤ 0.50003 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
  have c₂ : |c - p * p| ≤ 7.1605e-9 * U := by rw [hU] at *; linarith
  have c₃ : |c| ≤ 7.1605e-9 := by have := abs_sub_abs_le_abs_sub c (p * p); rw [hU] at *; linarith
  have q : |c * g - p * p * G| ≤ 7.1612e-9 * U := by
    have m₁ := abs_mul_le c₂ g₃
    have m₂ := abs_mul_le pp g₂
    have e : c * g - p * p * G = (c - p * p) * g + p * p * (g - G) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith
  have q' := abs_mul_le c₃ g₃
  have S : 1 + p + p * p * G = ∑ m ∈ Finset.range 6, p ^ m / m.factorial := by
    rw [hG, polyFrom_eq]
    norm_num [Finset.sum_range_succ, Nat.factorial, expA]; ring
  have t₁ := exp_bound (x := p) (by linarith) (n := 6) (by norm_num)
  rw [← S] at t₁
  have t₂ : |p| ^ 6 * (((6 : ℕ).succ : ℝ) / ((6 : ℕ).factorial * (6 : ℕ))) ≤ 1e-11 * U := by
    calc _ ≤ (8.4619e-5 : ℝ) ^ 6 * (((6 : ℕ).succ : ℝ) / ((6 : ℕ).factorial * (6 : ℕ))) := by gcongr
      _ ≤ _ := by rw [hU]; norm_num [Nat.factorial]
  have l₁ : |l| ≤ 8.4619e-5 * U := by rw [hU] at *; linarith
  have a := exp_add_small (p := p) (l := l) (by linarith) (l₁.trans (by rw [hU]; norm_num))
  have a' : |l| * (1.001 * |p| + 1.002 * |l|) ≤ 8.4619e-5 * U * 8.4704e-5 := by
    have : 1.001 * |p| + 1.002 * |l| ≤ 8.4704e-5 := by rw [hU] at l₁; linarith
    gcongr
  rw [show p + l = r.val from rfl] at a
  have f := b.rnd_err (c * g + l)
  have f' := abs_add_le (c * g) l
  constructor
  · have split : b.rnd (c * g + l) - (exp r.val - 1 - p) = (b.rnd (c * g + l) - (c * g + l)) + (c * g - p * p * G)
        - (exp p - (1 + p + p * p * G)) - (exp r.val - (exp p + l)) := by ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [hU] at *; linarith
  · have f'' := abs_sub_abs_le_abs_sub (b.rnd (c * g + l)) (c * g + l)
    rw [hU] at *; linarith

/-- The lean kernel before its scaling: a last exact sum, within `2.6e-8·U` relatively. -/
theorem leanExpCore_err (b : Build) {r t : DD ℝ} {τ : ℝ} (hr : r.Ok) (hr' : |r.hi| ≤ 8.4619e-5) (ht : t.Ok)
    (h₁ : 1 ≤ τ) (he : |t.val - τ| ≤ 16.1 / 2 ^ 106 * τ) :
    ∃ x y, IsDouble x ∧ IsDouble y ∧ Leads x y ∧ b.leanExpCore r t = b.fastTwoSum x y
      ∧ |(b.leanExpCore r t).val - τ * exp r.val| ≤ 2.6e-8 * U * τ := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have ηt : 1000000 * η ≤ U * U * τ := hη'.trans (le_mul_of_one_le_right (by have := U_pos; positivity) h₁)
  obtain ⟨e₁, e₂⟩ := leanTail_err b hr hr'
  have ex : |exp r.val| ≤ 1.0001 := by
    have hv := hr.val_le
    have := abs_exp_sub_one_le (d := r.val) (by rw [hU] at hv; linarith [abs_nonneg r.hi])
    have : |exp r.val| ≤ |exp r.val - 1| + 1 := by
      calc |exp r.val| = |(exp r.val - 1) + 1| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_one])
    rw [hU] at hv; linarith [abs_nonneg r.hi]
  -- the table value's size, against τ
  have tv := abs_sub_abs_le_abs_sub t.val τ
  have tv' := abs_sub_abs_le_abs_sub τ t.val
  rw [abs_sub_comm] at tv'
  have τa : |τ| = τ := abs_of_pos (by linarith)
  rw [τa] at tv tv'
  have t₁ : |t.hi| ≤ 1.000001 * τ := by have := ht.hi_le; rw [hU] at this; linarith
  have t₂ : 0.999999 * τ ≤ |t.hi| := by have := ht.val_le; rw [hU] at this; linarith [abs_nonneg t.hi]
  have t₃ : |t.lo| ≤ 1.000001 * U * τ := by have := ht.small; rw [hU] at *; linarith
  unfold Machine.leanExpCore
  dsimp only
  set tp := b.rnd (b.rnd (r.hi * r.hi) * b.horner b.expCoef r.hi 4 2 + r.lo)
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec ht.hi hr.hi
  have tr := abs_mul_le t₁ hr'
  set p := b.twoProd t.hi r.hi
  have p₆ := abs_sub_abs_le_abs_sub p.hi (t.hi * r.hi)
  have p₇ : |p.hi| ≤ 0.0001 * τ := by rw [hU] at *; linarith
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec ht.hi p₁ (.inl (by linarith))
  have s₄ := (b.sum_err ht.hi p₁).1
  rw [← s₃] at s₄
  set s := b.fastTwoSum t.hi p.hi
  have s₅ := abs_add_le t.hi p.hi
  have s₆ := abs_sub_abs_le_abs_sub s.hi (t.hi + p.hi)
  have s₇ := s₁.small
  have s₈ : |t.hi| ≤ |t.hi + p.hi| + |p.hi| := by
    calc |t.hi| = |(t.hi + p.hi) - p.hi| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have s₉ := abs_sub_abs_le_abs_sub (t.hi + p.hi) s.hi
  rw [abs_sub_comm] at s₉
  have b₀ : |p.lo| ≤ 0.0001 * U * τ := by rw [hU] at *; linarith
  obtain ⟨c₀, k₀⟩ := step_err b b₀ t₃
  set a₀ := b.rnd (p.lo + t.lo)
  have k₀ : |a₀| ≤ 1.0002 * U * τ := k₀.trans (by rw [hU] at *; linarith)
  have b₁ : |s.lo| ≤ 1.0002 * U * τ := by rw [hU] at *; linarith
  obtain ⟨c₁, k₁⟩ := step_err b b₁ k₀
  set a₁ := b.rnd (s.lo + a₀)
  have k₁ : |a₁| ≤ 2.0005 * U * τ := k₁.trans (by rw [hU] at *; linarith)
  obtain ⟨c₂, k₂⟩ := step_err b (abs_mul_le t₃ hr') k₁
  set a₂ := b.rnd (t.lo * r.hi + a₁)
  have k₂ : |a₂| ≤ 2.001 * U * τ := k₂.trans (by rw [hU] at *; linarith)
  obtain ⟨c₃, k₃⟩ := step_err b (abs_mul_le t₁ e₂) k₂
  have k₃ : |b.rnd (t.hi * tp + a₂)| ≤ 3.6e-9 * τ := k₃.trans (by rw [hU] at *; linarith)
  have l : Leads s.hi (b.rnd (t.hi * tp + a₂)) := .inl (by rw [hU] at s₄; linarith)
  refine ⟨_, _, s₁.hi, b.rnd_double _, l, rfl, ?_⟩
  rw [(b.fastTwoSum_spec s₁.hi (b.rnd_double _) l).2.1]
  have m₁ := abs_mul_le t₃ e₂
  have m₂ : |t.val * (tp - (exp r.val - 1 - r.hi))| ≤ 1.00001 * τ * (1.8e-8 * U) := by
    refine abs_mul_le ?_ e₁; linarith
  have m₃ := abs_mul_le he ex
  have split : s.hi + b.rnd (t.hi * tp + a₂) - τ * exp r.val
      = (b.rnd (t.hi * tp + a₂) - (t.hi * tp + a₂)) + (a₂ - (t.lo * r.hi + a₁)) + (a₁ - (s.lo + a₀)) + (a₀ - (p.lo + t.lo))
        + (p.val - t.hi * r.hi) - t.lo * tp + t.val * (tp - (exp r.val - 1 - r.hi)) + (t.val - τ) * exp r.val := by
    unfold DD.val at *; linear_combination s₂
  rw [split]
  have tri : ∀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ, |c₁ + c₂ + c₃ + c₄ + c₅ - c₆ + c₇ + c₈|
      ≤ |c₁| + |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + |c₇| + |c₈| := fun c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ => by
    rw [abs_le]
    constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄, le_abs_self c₅,
      le_abs_self c₆, le_abs_self c₇, le_abs_self c₈, neg_le_abs c₁, neg_le_abs c₂, neg_le_abs c₃, neg_le_abs c₄,
      neg_le_abs c₅, neg_le_abs c₆, neg_le_abs c₇, neg_le_abs c₈]
  refine (tri _ _ _ _ _ _ _ _).trans ?_
  rw [hU] at *
  linarith only [c₀, c₁, c₂, c₃, p₃, m₁, m₂, m₃, hη, ηt, h₁]

/-! ## The full kernel -/

theorem fullExpTail (b : Build) {z z' : ℝ} (hz : |z| ≤ (rExpDD : ℚ)) (hz' : |z' - z| ≤ ((2 * u : ℚ) : ℝ) * (rExpDD : ℚ)) :
    |polyFrom (fun k => ((expA k : ℚ) : ℝ)) z 4 4| ≤ 0.041668
      ∧ |b.horner b.expCoef z' 4 4 - polyFrom (fun k => ((expA k : ℚ) : ℝ)) z 4 4| ≤ 0.083338 * U := by
  have h := horner_err b (c := b.expCoef) (a := expA) (e := fun k => coefErr k.factorial) (by unfold rExpDD; norm_num)
    (by unfold u; norm_num) (fun k => coefErr_nonneg _) hz hz' 4 4 fun i hi => expCoef_err b (by omega)
  have v : (hornerBound expA (fun k => coefErr k.factorial) rExpDD (2 * u) 4 4).1 ≤ 41668 / 1000000
      ∧ (hornerBound expA (fun k => coefErr k.factorial) rExpDD (2 * u) 4 4).2 ≤ 83338 / 1000000 * u := by decide +kernel
  have cast := fun {x y : ℚ} (h : x ≤ y) => (Rat.cast_le (K := ℝ)).2 h
  have w₁ := cast v.1; have w₂ := cast v.2
  rw [Rat.cast_mul, u_cast] at w₂
  exact ⟨h.1.trans (w₁.trans (by norm_num)), h.2.trans (w₂.trans (by norm_num))⟩

/-- e^r − 1 in double-double. -/
theorem fullExpm_err (b : Build) {r : DD ℝ} (hr : r.Ok) (hv : |r.val| ≤ 8.4619e-5) :
    (b.fullExpm r).Near (exp r.val - 1) (0.08 / 2 ^ 106) := by
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have hs := Build.η_le_slack
  have v₂ : |r.val ^ 2| ≤ 7.1604e-9 := by
    rw [abs_pow]; calc _ ≤ (8.4619e-5 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have r₀ : r.Near r.val 0 := ⟨hr, by simp⟩
  have hq : (b.ddSqr r).Near (r.val ^ 2) (4.4e-8 / 2 ^ 106) := r₀.sqr b hv (by norm_num)
  have rh := r₀.hi_near hv
  have rh' : |r.hi| ≤ 8.46191e-5 := (r₀.hi_le hv).trans (by norm_num)
  have rd : ((rExpDD : ℚ) : ℝ) = 8.462e-5 := by norm_num [rExpDD]
  obtain ⟨g₁, g₂⟩ := fullExpTail b (z := r.val) (z' := r.hi) (by rw [rd]; linarith)
    (rh.trans (by rw [rd]; push_cast; rw [u_cast, hU]; norm_num))
  have hη'' := Build.η_le_U
  unfold Machine.fullExpm
  dsimp only
  set g := b.horner b.expCoef r.hi 4 4
  set G := polyFrom (fun k => ((expA k : ℚ) : ℝ)) r.val 4 4 with hG
  have w : |b.rnd (r.hi * g) - r.val * G| ≤ 1.42e-5 / 2 ^ 53 := by
    have e₁ := b.rnd_err (r.hi * g)
    have g₃ : |g| ≤ 0.041669 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
    have m₁ := abs_mul_le rh' g₃
    have m₂ := abs_mul_le rh g₁
    have m₃ := abs_mul_le rh' g₂
    have split : b.rnd (r.hi * g) - r.val * G = (b.rnd (r.hi * g) - r.hi * g) + r.hi * (g - G) + (r.hi - r.val) * G := by ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [hU] at *; norm_num at *; linarith
  have i₁ : (b.ddInv 6).Near (1 / 6) (0.1667 / 2 ^ 105) := by
    have := ddInv_near b (n := 6) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have i₂ : (b.ddInv 2).Near (1 / 2) (0.5001 / 2 ^ 105) := by
    have := ddInv_near b (n := 2) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have u₁ := abs_mul_le hv g₁
  have s₁ := i₁.addBigOne b (b.rnd_double _) w (L := 0.1666) (V := 0.16667) (W := 3.6e-6) (E := 1.4201e-5 / 2 ^ 53)
    (by norm_num) (by norm_num) (u₁.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₁ := b.ddAddBigOne (b.ddInv 6) (b.rnd (r.hi * g))
  have a₁ : |1 / 6 + r.val * G| ≤ 0.16668 := (abs_add_le _ _).trans (by norm_num at u₁ ⊢; linarith)
  have s₂ := r₀.mul b s₁ (E := 1.202e-9 / 2 ^ 53) hv a₁ (by norm_num)
  have a₂ := abs_mul_le hv a₁
  have s₃ := i₂.addBig b s₂ (L := 0.5) (V := 0.5) (W := 1.42e-5) (E := 1.2021e-9 / 2 ^ 53)
    (by norm_num) (by norm_num) (a₂.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₃ := b.ddAddBig (b.ddInv 2) (b.ddMul r p₁)
  have a₃ : |1 / 2 + r.val * (1 / 6 + r.val * G)| ≤ 0.50002 := (abs_add_le _ _).trans (by norm_num at a₂ ⊢; linarith)
  have s₄ := hq.mul b s₃ (E := 0.0776 / 2 ^ 106) v₂ a₃ (by norm_num)
  have H := abs_nonneg r.hi
  set q := b.ddSqr r
  set y := b.ddMul q p₃
  -- the square is far below r
  have y₁ : |y.hi| ≤ 1e-4 * |r.hi| + 20 * η := by
    have k₁ := (ddMul_hi b hq.ok s₃.ok).1
    have k₂ : |p₃.hi| ≤ 0.50003 := (s₃.hi_le a₃).trans (by norm_num)
    have k₃ : |q.hi| ≤ 8.5e-5 * |r.hi| + 9 * η := by
      obtain ⟨j₁, j₂⟩ := b.ddSqr_err hr
      have j₃ := j₁.hi_le
      have j₄ := abs_sub_abs_le_abs_sub q.val (r.val * r.val)
      have j₅ : |r.val * r.val| ≤ 8.46191e-5 * |r.hi| := by
        have : |r.val| ≤ 1.000001 * |r.hi| := by have := hr.val_le; rw [hU] at this; linarith
        exact (abs_mul_le hv this).trans (by linarith)
      have j₆ : |r.hi| * |r.hi| ≤ 8.46191e-5 * |r.hi| := by gcongr
      change |q.val - _| ≤ _ at j₂
      change |q.hi| ≤ _ * |q.val| at j₃
      rw [UU_val] at j₂
      rw [hU] at j₃
      linarith [abs_nonneg q.val]
    have k₄ : |q.hi| * |p₃.hi| ≤ |q.hi| * 0.50003 := by gcongr
    linarith
  obtain ⟨o₁, o₂⟩ := b.ddAddBig_err hr s₄.ok (Build.leads_of (by linarith)) (by
    have : |r.hi| ≤ |r.hi + y.hi| + |y.hi| := by
      calc |r.hi| = |(r.hi + y.hi) - y.hi| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith)
  refine ⟨o₁, ?_⟩
  have S : 1 + r.val + r.val ^ 2 * (1 / 2 + r.val * (1 / 6 + r.val * G)) = ∑ m ∈ Finset.range 8, r.val ^ m / m.factorial := by
    rw [hG, polyFrom_eq]
    norm_num [Finset.sum_range_succ, Nat.factorial, expA]; ring
  have t₁ := exp_bound (x := r.val) (by linarith) (n := 8) (by norm_num)
  rw [← S] at t₁
  have t₂ : |r.val| ^ 8 * (((8 : ℕ).succ : ℝ) / ((8 : ℕ).factorial * (8 : ℕ))) ≤ 1e-4 / 2 ^ 106 := by
    calc _ ≤ (8.4619e-5 : ℝ) ^ 8 * (((8 : ℕ).succ : ℝ) / ((8 : ℕ).factorial * (8 : ℕ))) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have split : (b.ddAddBig r y).val - (exp r.val - 1) = ((b.ddAddBig r y).val - (r.val + y.val))
      + (y.val - r.val ^ 2 * (1 / 2 + r.val * (1 / 6 + r.val * G)))
      - (exp r.val - (1 + r.val + r.val ^ 2 * (1 / 2 + r.val * (1 / 6 + r.val * G)))) := by ring
  rw [split]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have e := s₄.err
  rw [UU_val] at o₂
  norm_num at *; linarith

/-- The full kernel before its scaling: within `19.4·U²` relatively. -/
theorem fullExpCore_err (b : Build) {r t : DD ℝ} {τ : ℝ} (hr : r.Ok) (hv : |r.val| ≤ 8.4619e-5) (ht : t.Ok)
    (h₁ : 1 ≤ τ) (he : |t.val - τ| ≤ 16.1 / 2 ^ 106 * τ) :
    ∃ x y, IsDouble x ∧ IsDouble y ∧ Leads x y ∧ b.fullExpCore r t = b.fastTwoSum x y
      ∧ |(b.fullExpCore r t).val - τ * exp r.val| ≤ 19.4 / 2 ^ 106 * τ := by
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have q := fullExpm_err b hr hv
  have m := abs_exp_sub_one_le (d := r.val) (by linarith)
  have m₁ : |exp r.val - 1| ≤ 8.4704e-5 := by linarith
  have ex : |exp r.val| ≤ 1.0001 := by
    have : |exp r.val| ≤ |exp r.val - 1| + 1 := by
      calc |exp r.val| = |(exp r.val - 1) + 1| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_one])
    linarith
  have tv := abs_sub_abs_le_abs_sub t.val τ
  have tv' := abs_sub_abs_le_abs_sub τ t.val
  rw [abs_sub_comm] at tv'
  have τa : |τ| = τ := abs_of_pos (by linarith)
  rw [τa] at tv tv'
  have t₁ : |t.hi| ≤ 1.000001 * τ := by have := ht.hi_le; rw [hU] at this; linarith
  have t₂ : 0.999999 * τ ≤ |t.hi| := by have := ht.val_le; rw [hU] at this; linarith [abs_nonneg t.hi]
  unfold Machine.fullExpCore
  set e := b.fullExpm r
  have e₁ : |e.hi| ≤ 8.471e-5 := (q.hi_le m₁).trans (by norm_num)
  obtain ⟨p₁, p₂⟩ := b.ddMul_err ht q.ok
  have p₃ := (ddMul_hi b ht q.ok).1
  set p := b.ddMul t e
  have te : |t.hi| * |e.hi| ≤ (1.000001 * τ) * 8.471e-5 := by gcongr
  have p₄ : |p.hi| ≤ 8.6e-5 * τ := by linarith
  have tp : |t.hi| ≤ |t.hi + p.hi| + |p.hi| := by
    calc |t.hi| = |(t.hi + p.hi) - p.hi| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  obtain ⟨X, Y, x₁, x₂, x₃, x₄, x₅⟩ := b.ddAddBig_form ht p₁ (.inl (by linarith))
    (by have := Build.slack_pos; linarith)
  refine ⟨X, Y, x₁, x₂, x₃, x₄, ?_⟩
  rw [x₄, (b.fastTwoSum_spec x₁ x₂ x₃).2.1]
  have m₂ := abs_mul_le (by linarith : |t.val| ≤ 1.00001 * τ) q.err
  have m₃ := abs_mul_le he ex
  have split : X + Y - τ * exp r.val = (X + Y - (t.val + p.val)) + (p.val - t.val * e.val) + t.val * (e.val - (exp r.val - 1))
      + (t.val - τ) * exp r.val := by ring
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  rw [UU_val] at x₅ p₂
  norm_num at *; linarith

/-! ## Scaled -/

/-- From the reduced argument to e^x: the power of 2, and the reduction's error. -/
theorem expScaled_err (b : Build) {x w : DD ℝ} {X Y τ E : ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 701)
    (hX : IsDouble X) (hY : IsDouble Y) (hl : Leads X Y) (hw : w = b.fastTwoSum X Y) (h₁ : 1 ≤ τ)
    (hτ : exp (b.ddExpSteps x * (log 2 / 4096)) = τ * 2 ^ (b.ddExpSteps x / 4096)) (E₀ : 0 ≤ E) (E₁ : E ≤ 1e-20)
    (he : |w.val - τ * exp (b.ddExpRest x).val| ≤ E * τ) :
    let v := b.ddScale w (b.ddExpSteps x / 4096)
    v.Ok ∧ 2 ^ (-1015 : ℤ) ≤ v.hi ∧ |v.val - exp x.val| ≤ (1.0004 * E + 3.03 / 2 ^ 106 * max 1 |x.hi|) * v.hi + η
      ∧ v.Tight := by
  intro v
  have hU := U_val
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := expRest_dd b hx hx'
  set k := b.ddExpSteps x
  set ρ := (b.ddExpRest x).val
  set θ := x.val - k * (log 2 / 4096) with hθ
  have D₀ : 3.02 / 2 ^ 106 * max 1 |x.hi| ≤ 1e-25 := by
    calc _ ≤ 3.02 / 2 ^ 106 * (701 : ℝ) := by gcongr; exact max_le (by norm_num) hx'
      _ ≤ _ := by norm_num
  have M : 0 ≤ max 1 |x.hi| := le_trans zero_le_one (le_max_left _ _)
  set D := 3.02 / 2 ^ 106 * max 1 |x.hi| with hD
  have m := abs_exp_sub_one_le (d := ρ) (by linarith)
  obtain ⟨m₁, m₂⟩ := abs_le.1 m
  have ex₁ : exp ρ ≤ 1.0001 := by linarith
  have ex₂ : 0.9999 ≤ exp ρ := by linarith
  -- e^x against the result
  have P : (0 : ℝ) < 2 ^ (k / 4096) := by positivity
  have e : exp x.val = τ * 2 ^ (k / 4096) * exp θ := by rw [← hτ, ← exp_add]; congr 1; rw [hθ]; ring
  have move : |exp ρ - exp θ| ≤ 1.0012 * D := by
    have e : exp ρ - exp θ = -(exp ρ * (exp (θ - ρ) - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
    rw [abs_sub_comm] at r₂
    have h := abs_exp_sub_one_le (r₂.trans (D₀.trans (by norm_num)))
    rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos ρ)]
    calc _ ≤ 1.0001 * (1.001 * D) := by gcongr; exact h.trans (by gcongr)
      _ ≤ _ := by have := (abs_nonneg _).trans r₂; linarith
  have D₁ : 0 ≤ D := by positivity
  have τ₀ : 0 < τ := by linarith
  have near : |w.val - τ * exp θ| ≤ (E + 1.0012 * D) * τ := by
    have := abs_mul_le (by rw [abs_of_pos τ₀] : |τ| ≤ τ) move
    calc _ = |(w.val - τ * exp ρ) + τ * (exp ρ - exp θ)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  obtain ⟨w₁, -, -⟩ := b.fastTwoSum_spec hX hY hl
  rw [← hw] at w₁
  have wτ : 0.9997 * τ ≤ w.hi := by
    have h₁ := (abs_le.1 he).1
    have h₂ : E * τ ≤ 1e-20 * τ := by gcongr
    have h₃ : 0.9999 * τ ≤ τ * exp ρ := by rw [mul_comm]; gcongr
    have h₄ := w₁.hi_near
    have h₅ := (abs_le.1 h₄).1
    have h₆ : |w.val| = w.val := abs_of_pos (by linarith)
    rw [h₆, hU] at h₅
    linarith
  have big : 3 / 4 ≤ |w.hi| := by rw [abs_of_pos (by linarith)]; linarith
  have kr : -1013 ≤ k / 4096 := by have := abs_le.1 r₅; omega
  obtain ⟨v₁, v₂, v₃, v₄⟩ := b.ddScale_normal hX hY hl hw (P := -1) (le_trans (by norm_num) big) (by norm_num)
    (m := k / 4096) (by omega)
  refine ⟨v₁, ?_, ?_, v₄⟩
  · rw [show v.hi = w.hi * 2 ^ (k / 4096) from v₂]
    calc (2 : ℝ) ^ (-1015 : ℤ) = 1 / 4 * 2 ^ (-1013 : ℤ) := by
          rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ w.hi * 2 ^ (k / 4096) :=
        mul_le_mul (by linarith) (zpow_le_zpow_right₀ (by norm_num) kr) (by positivity) (by linarith)
  · have s : |w.val - τ * exp θ| ≤ (1.0004 * E + 3.03 / 2 ^ 106 * max 1 |x.hi|) * w.hi := by
      refine near.trans ?_
      have c₁ : τ ≤ 1.00031 * w.hi := by linarith
      have c₂ : E + 1.0012 * D = E + 3.023624 / 2 ^ 106 * max 1 |x.hi| := by rw [hD]; ring
      rw [c₂]
      have W₀ : 0 ≤ w.hi := by linarith
      calc _ ≤ (E + 3.023624 / 2 ^ 106 * max 1 |x.hi|) * (1.00031 * w.hi) := by gcongr
        _ = (1.00031 * E + 1.00031 * 3.023624 / 2 ^ 106 * max 1 |x.hi|) * w.hi := by ring
        _ ≤ _ := by gcongr <;> norm_num
    rw [show v.hi = w.hi * 2 ^ (k / 4096) from v₂, e]
    calc _ = |(v.val - w.val * 2 ^ (k / 4096)) + (w.val - τ * exp θ) * 2 ^ (k / 4096)| := by congr 1; ring
      _ ≤ |v.val - w.val * 2 ^ (k / 4096)| + |(w.val - τ * exp θ) * 2 ^ (k / 4096)| := abs_add_le _ _
      _ ≤ η + ((1.0004 * E + 3.03 / 2 ^ 106 * max 1 |x.hi|) * w.hi) * 2 ^ (k / 4096) := by
        rw [abs_mul _ ((2 : ℝ) ^ (k / 4096)), abs_of_pos P]; gcongr
      _ = _ := by ring

/-- **The lean kernel** for |x| ≤ 701, in every build. -/
theorem leanExp_err (b : Build) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 701) :
    (b.leanExp x).Ok ∧ 2 ^ (-1015 : ℤ) ≤ (b.leanExp x).hi
      ∧ |(b.leanExp x).val - exp x.val| ≤ (2.602e-8 * U + 3.03 / 2 ^ 106 * max 1 |x.hi|) * (b.leanExp x).hi + η
      ∧ (b.leanExp x).Tight := by
  obtain ⟨r₁, -, r₃, -, -⟩ := expRest_dd b hx hx'
  obtain ⟨τ, t₁, -, t₃, t₄, t₅⟩ := expTable_dd b (b.ddExpSteps x)
  obtain ⟨X, Y, h₁, h₂, h₃, h₄, h₅⟩ := leanExpCore_err b r₁ r₃ t₃ t₁ t₄
  obtain ⟨v₁, v₂, v₃, v₄⟩ := expScaled_err b hx hx' h₁ h₂ h₃ h₄ t₁ t₅ (by have := U_pos; positivity) (by rw [U_val]; norm_num) h₅
  refine ⟨v₁, v₂, v₃.trans ?_, v₄⟩
  have : 0 ≤ (b.ddScale (b.leanExpCore (b.ddExpRest x) (b.ddExpTable (b.ddExpSteps x))) (b.ddExpSteps x / 4096)).hi :=
    le_trans (by positivity) v₂
  change _ ≤ (2.602e-8 * U + 3.03 / 2 ^ 106 * max 1 |x.hi|)
    * (b.ddScale (b.leanExpCore (b.ddExpRest x) (b.ddExpTable (b.ddExpSteps x))) (b.ddExpSteps x / 4096)).hi + η
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ this) le_rfl
  have := U_pos
  linarith

/-- **The full kernel** for |x| ≤ 701, in every build. -/
theorem fullExp_err (b : Build) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 701) :
    (b.fullExp x).Ok ∧ 2 ^ (-1015 : ℤ) ≤ (b.fullExp x).hi
      ∧ |(b.fullExp x).val - exp x.val| ≤ (19.41 / 2 ^ 106 + 3.03 / 2 ^ 106 * max 1 |x.hi|) * (b.fullExp x).hi + η
      ∧ (b.fullExp x).Tight := by
  obtain ⟨r₁, -, -, r₄, -⟩ := expRest_dd b hx hx'
  obtain ⟨τ, t₁, -, t₃, t₄, t₅⟩ := expTable_dd b (b.ddExpSteps x)
  obtain ⟨X, Y, h₁, h₂, h₃, h₄, h₅⟩ := fullExpCore_err b r₁ r₄ t₃ t₁ t₄
  obtain ⟨v₁, v₂, v₃, v₄⟩ := expScaled_err b hx hx' h₁ h₂ h₃ h₄ t₁ t₅ (by positivity) (by norm_num) h₅
  refine ⟨v₁, v₂, v₃.trans ?_, v₄⟩
  have : 0 ≤ (b.ddScale (b.fullExpCore (b.ddExpRest x) (b.ddExpTable (b.ddExpSteps x))) (b.ddExpSteps x / 4096)).hi :=
    le_trans (by positivity) v₂
  change _ ≤ (19.41 / 2 ^ 106 + 3.03 / 2 ^ 106 * max 1 |x.hi|)
    * (b.ddScale (b.fullExpCore (b.ddExpRest x) (b.ddExpTable (b.ddExpSteps x))) (b.ddExpSteps x / 4096)).hi + η
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ this) le_rfl
  linarith

end Libq
