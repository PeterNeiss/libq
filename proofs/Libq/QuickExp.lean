module

public import Libq.DDExp
public import Libq.QuickTrig

/-!
# The quick kernel of exp

`quick_exp_value` (include/q/math/detail/dd.hpp) of a double x, |x| ≤ 700: the reduced argument and e^r − 1 in double, the
two table entries' product with its error, and the sum of the two parts as it is. In every build the value lies within
`6·10^-20` of itself.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- The low parts of ln 2/4096 in one double. -/
def quickLn : ℚ := 0x1d1cf79abc9e3b / 2 ^ 96
/-- `Ln2.Hi`: ln 2 as a double. -/
def ln2Double : ℚ := 0x162e42fefa39ef / 2 ^ 53

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- k: the integer that the sum with 1.5·2^52 leaves at its end. -/
def quickExpSteps (x : α) : ℤ := b.nint (b.rnd (b.rnd (x * (invLn4096 : α) + 6755399441055744) - 6755399441055744))
/-- x − k·ln 2/4096. -/
def quickExpRest (x : α) : α :=
  let k : α := b.quickExpSteps x
  b.rnd (-k * (quickLn : α) + b.rnd (-k * (lnPart 0 : α) + x))
/-- e^r − 1. -/
def quickExpm (r : α) : α := b.rnd (b.rnd (r * r) * b.horner b.expCoef r 3 2 + r)
/-- `quick_exp_value` from the table's entries `t` and `t'`, with the power of two in `t`. -/
def quickExpOf (t t' : DD α) (m : ℤ) (r : α) : DD α :=
  let ah := b.rnd (t.hi * 2 ^ m)
  let al := b.rnd (t.lo * 2 ^ m)
  let p := b.twoProd ah t'.hi
  ⟨p.hi, b.rnd (p.hi * b.quickExpm r + b.rnd (ah * t'.lo + b.rnd (al * t'.hi + p.lo)))⟩
/-- With the tables as arguments: `Check.lean` computes them once. -/
def quickExpWith (table table' : ℕ → DD α) (x : α) : DD α :=
  let k := b.quickExpSteps x
  b.quickExpOf (table (k / 64 % 64).toNat) (table' (k % 64).toNat) (k / 4096) (b.quickExpRest x)
def quickExp : α → DD α := b.quickExpWith b.expTable b.expTable'
/-- The same in parts, before the last product. -/
def quickExpPartsOf (t t' : DD α) (m : ℤ) (r : α) : QuickParts α :=
  let ah := b.rnd (t.hi * 2 ^ m)
  let al := b.rnd (t.lo * 2 ^ m)
  let p := b.twoProd ah t'.hi
  ⟨p.hi, p.hi, b.quickExpm r, b.rnd (ah * t'.lo + b.rnd (al * t'.hi + p.lo))⟩
def quickExpPartsWith (table table' : ℕ → DD α) (x : α) : QuickParts α :=
  let k := b.quickExpSteps x
  b.quickExpPartsOf (table (k / 64 % 64).toNat) (table' (k % 64).toNat) (k / 4096) (b.quickExpRest x)
def quickExpParts : α → QuickParts α := b.quickExpPartsWith b.expTable b.expTable'

/-- `quick_exp2_value`: k from 4096·x, and r = (x − k/4096)·ln 2, whose difference is exact. -/
def quickExp2Steps (x : α) : ℤ := b.nint (b.rnd (b.rnd (x * 4096 + 6755399441055744) - 6755399441055744))
def quickExp2Rest (x : α) : α := b.rnd (b.rnd (b.quickExp2Steps x * (-1 / 4096) + x) * (ln2Double : α))
def quickExp2PartsWith (table table' : ℕ → DD α) (x : α) : QuickParts α :=
  let k := b.quickExp2Steps x
  b.quickExpPartsOf (table (k / 64 % 64).toNat) (table' (k % 64).toNat) (k / 4096) (b.quickExp2Rest x)
def quickExp2Parts : α → QuickParts α := b.quickExp2PartsWith b.expTable b.expTable'
def quickExp2 (x : α) : DD α :=
  let k := b.quickExp2Steps x
  b.quickExpOf (b.expTable (k / 64 % 64).toNat) (b.expTable' (k % 64).toNat) (k / 4096) (b.quickExp2Rest x)

end Machine

/-! ## The reduction -/

/-- k is within half a step of 4096·x/ln 2, and a little. -/
theorem quickExpSteps_near (b : Build) {x : ℝ} (hx' : |x| ≤ 700) :
    |x - b.quickExpSteps x * (log 2 / 4096)| ≤ 1 / 2 * (log 2 / 4096) + 2 * U * |x| ∧ |((b.quickExpSteps x : ℤ) : ℝ)| ≤ 4137001 := by
  have h₁ := log_two_gt_d9
  have h₂ := log_two_lt_d9
  have hU := U_val
  have near : |x * (invLn4096 : ℚ) - b.quickExpSteps x| ≤ 1 / 2 := by
    refine magic_near b ?_
    have i : |((invLn4096 : ℚ) : ℝ)| ≤ 5910 := by norm_num [invLn4096, abs_le]
    exact (abs_mul_le hx' i).trans (by norm_num)
  set k := b.quickExpSteps x with hk
  set C := log 2 / 4096 with hC
  have C₀ : 0 < C := by linarith
  have inv : |((invLn4096 : ℚ) : ℝ) * C - 1| ≤ 2 * U := by
    have near := log_two_near
    have hε : (2 : ℝ) ^ (-86 : ℤ) = 1 / 77371252455336267181195264 := by norm_num
    rw [hε] at near
    obtain ⟨n₁, n₂⟩ := abs_le.1 near
    rw [hU, abs_le, hC]
    norm_num [invLn4096, ln2Hi, ln2Lo] at *
    constructor <;> linarith
  have q : |x - k * C| ≤ 1 / 2 * C + 2 * U * |x| := by
    have e : x - k * C = (x * (invLn4096 : ℚ) - k) * C - x * ((invLn4096 : ℚ) * C - 1) := by ring
    have a₁ : |(x * (invLn4096 : ℚ) - k) * C| ≤ 1 / 2 * C := by rw [abs_mul, abs_of_pos C₀]; gcongr
    have a₂ : |x * ((invLn4096 : ℚ) * C - 1)| ≤ |x| * (2 * U) := by rw [abs_mul]; gcongr
    rw [e]; refine (abs_sub _ _).trans ?_; linarith
  refine ⟨q, ?_⟩
  have a : |x * ((invLn4096 : ℚ) : ℝ)| ≤ 700 * 5909.4 := abs_mul_le hx' (by norm_num [invLn4096, abs_le])
  have := abs_sub (x * ((invLn4096 : ℚ) : ℝ)) (x * (invLn4096 : ℚ) - k)
  rw [show x * ((invLn4096 : ℚ) : ℝ) - (x * (invLn4096 : ℚ) - k) = k by ring] at this
  linarith

/-- ln 2/4096 against its first part and the rest in one double. -/
theorem quickLn_near : |log 2 / 4096 - ((lnPart 0 : ℚ) + (quickLn : ℚ))| ≤ 2.9e-30 := by
  have h₁ := log_two_gt_d9
  have h₂ := log_two_lt_d9
  obtain ⟨-, -, -, -, -, -, -, -, p₇, -⟩ := ln_parts
  set C := log 2 / 4096
  have e : |((lnPart 1 : ℚ) : ℝ) + (lnPart 2 : ℚ) + (lnPart 3 : ℚ) - (quickLn : ℚ)| ≤ 2.85e-30 := by
    rw [abs_le]; constructor <;> norm_num [lnPart, quickLn]
  have := abs_add_le (C - ((lnPart 0 : ℚ) + (lnPart 1 : ℚ) + (lnPart 2 : ℚ) + (lnPart 3 : ℚ)))
    (((lnPart 1 : ℚ) : ℝ) + (lnPart 2 : ℚ) + (lnPart 3 : ℚ) - (quickLn : ℚ))
  rw [show C - ((lnPart 0 : ℚ) + (lnPart 1 : ℚ) + (lnPart 2 : ℚ) + (lnPart 3 : ℚ))
    + (((lnPart 1 : ℚ) : ℝ) + (lnPart 2 : ℚ) + (lnPart 3 : ℚ) - (quickLn : ℚ)) = C - ((lnPart 0 : ℚ) + (quickLn : ℚ)) by
      ring] at this
  norm_num at p₇ e this ⊢; linarith

/-- **The reduced argument**: one rounding, at its own size. -/
theorem quickExpRest_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 700) :
    |b.quickExpRest x| ≤ 8.4615e-5 ∧ |b.quickExpRest x - (x - b.quickExpSteps x * (log 2 / 4096))| ≤ 8.4615e-5 * U + 1.3e-23
      ∧ |b.quickExpSteps x| ≤ 4142500 := by
  have h₁ := log_two_gt_d9
  have h₂ := log_two_lt_d9
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  obtain ⟨q, K⟩ := quickExpSteps_near b hx'
  set k := b.quickExpSteps x with hk
  set C := log 2 / 4096 with hC
  have C₀ : 0 < C := by linarith
  have K' : |k| ≤ 4142500 := by
    have : |(k : ℝ)| ≤ 4142500 := by linarith
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have d₀ : IsDouble ((k : ℝ) * (lnPart 0 : ℚ)) := by
    have := short_double (k := k) (m := 0x58b90bfb) (e := -43)
      (by rw [abs_of_pos (by norm_num : (0 : ℤ) < 0x58b90bfb)]; omega) (by norm_num)
    convert this using 2; norm_num [lnPart]
  have parts := quickLn_near
  rw [← hC] at parts
  have s₁ : C / 4294967296 ≤ C - (lnPart 0 : ℚ) := by
    have := (abs_le.1 parts).1; norm_num [lnPart, quickLn] at this ⊢; linarith
  have s₂ : C - (lnPart 0 : ℚ) ≤ C / 536870912 := by
    have := (abs_le.1 parts).2; norm_num [lnPart, quickLn] at this ⊢; linarith
  have e₀ := first_double hx C₀ q s₁ s₂ d₀
  have shape : b.quickExpRest x = b.rnd (-(k : ℝ) * (quickLn : ℚ) + (x - k * (lnPart 0 : ℚ))) := by
    unfold Machine.quickExpRest
    dsimp only
    rw [← hk, show -(k : ℝ) * (lnPart 0 : ℚ) + x = x - k * (lnPart 0 : ℚ) by ring, b.rnd_eq e₀]
  have c₀ : |(k : ℝ) * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ)))| ≤ 4137001 * 2.9e-30 := abs_mul_le K parts
  have q₂ : |x - k * C| ≤ 8.46132e-5 := by
    refine q.trans ?_
    have : 2 * U * |x| ≤ 2 * U * 700 := by have := U_pos; gcongr
    rw [hU] at this ⊢; linarith
  have e : -(k : ℝ) * (quickLn : ℚ) + (x - k * (lnPart 0 : ℚ)) = (x - k * C) + k * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ))) := by ring
  rw [shape, e]
  have v := abs_add_le (x - k * C) (k * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ))))
  have f := b.rnd_err ((x - k * C) + k * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ))))
  set V := (x - k * C) + k * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ))) with hV
  have f' := abs_sub_abs_le_abs_sub (b.rnd V) V
  have ηs : η ≤ 1e-50 := by norm_num at hη' ⊢; linarith
  refine ⟨by rw [hU] at f; linarith, ?_, K'⟩
  have g := abs_add_le (b.rnd V - V) (k * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ))))
  rw [show b.rnd V - V + k * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ))) = b.rnd V - (x - k * C) by rw [hV]; ring] at g
  rw [hU] at *; linarith

/-! ## The kernel -/

theorem quickExpTail_err (b : Build) {z : ℝ} (hz : |z| ≤ (rExpDD : ℚ)) :
    |polyFrom (fun k => ((expA k : ℚ) : ℝ)) z 3 2| ≤ 0.50002
      ∧ |b.horner b.expCoef z 3 2 - polyFrom (fun k => ((expA k : ℚ) : ℝ)) z 3 2| ≤ 0.50005 * U := by
  have hR : (0 : ℚ) ≤ rExpDD := by unfold rExpDD; norm_num
  have h := horner_err b (c := b.expCoef) (a := expA) (e := fun k => coefErr k.factorial) hR le_rfl
    (fun k => coefErr_nonneg _) hz (z' := z) (by simp) 3 2 fun i hi => expCoef_err b (by omega)
  have v : (hornerBound expA (fun k => coefErr k.factorial) rExpDD 0 3 2).1 ≤ 50002 / 100000
      ∧ (hornerBound expA (fun k => coefErr k.factorial) rExpDD 0 3 2).2 ≤ 50005 / 100000 * u := by decide +kernel
  have w₁ := (Rat.cast_le (K := ℝ)).2 v.1; have w₂ := (Rat.cast_le (K := ℝ)).2 v.2
  rw [Rat.cast_mul, u_cast] at w₂
  exact ⟨h.1.trans (w₁.trans (by norm_num)), h.2.trans (w₂.trans (by norm_num))⟩

/-- e^r − 1 in double, of a double r. -/
theorem quickExpm_err (b : Build) {p : ℝ} (hp : |p| ≤ 8.4615e-5) :
    |b.quickExpm p - (exp p - 1)| ≤ 8.463e-5 * U + 4.4e-23 ∧ |b.quickExpm p| ≤ 8.462e-5 := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have rv : ((rExpDD : ℚ) : ℝ) = 8.462e-5 := by norm_num [rExpDD]
  obtain ⟨g₁, g₂⟩ := quickExpTail_err b (z := p) (by rw [rv]; linarith)
  unfold Machine.quickExpm
  set g := b.horner b.expCoef p 3 2
  set G := polyFrom (fun k => ((expA k : ℚ) : ℝ)) p 3 2 with hG
  have pp := abs_mul_le hp hp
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
  have S : 1 + p + p * p * G = ∑ m ∈ Finset.range 5, p ^ m / m.factorial := by
    rw [hG, polyFrom_eq]
    norm_num [Finset.sum_range_succ, Nat.factorial, expA]; ring
  have t₁ := exp_bound (x := p) (by linarith) (n := 5) (by norm_num)
  rw [← S] at t₁
  have t₂ : |p| ^ 5 * (((5 : ℕ).succ : ℝ) / ((5 : ℕ).factorial * (5 : ℕ))) ≤ 4.34e-23 := by
    calc _ ≤ (8.4615e-5 : ℝ) ^ 5 * (((5 : ℕ).succ : ℝ) / ((5 : ℕ).factorial * (5 : ℕ))) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have f := b.rnd_err (c * g + p)
  have f' := abs_add_le (c * g) p
  constructor
  · have split : b.rnd (c * g + p) - (exp p - 1) = (b.rnd (c * g + p) - (c * g + p)) + (c * g - p * p * G)
        - (exp p - (1 + p + p * p * G)) := by ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [hU] at *; linarith
  · have f'' := abs_sub_abs_le_abs_sub (b.rnd (c * g + p)) (c * g + p)
    rw [hU] at *; linarith

set_option maxHeartbeats 1000000 in
/-- **From k and the rest r** of x = k·ln 2/4096 + r, in every build: two doubles, the second one small, and their sum's error,
both against the first. -/
theorem quickExpOf_all (b : Build) {x r : ℝ} {k : ℤ} (r₁ : |r| ≤ 8.4615e-5)
    (r₂ : |r - (x - k * (log 2 / 4096))| ≤ 8.4615e-5 * U + 2.9e-21) (k₁ : |k| ≤ 4145000) :
    let v := b.quickExpOf (b.expTable (k / 64 % 64).toNat) (b.expTable' (k % 64).toNat) (k / 4096) r
    let w := b.quickExpPartsOf (b.expTable (k / 64 % 64).toNat) (b.expTable' (k % 64).toNat) (k / 4096) r
    IsDouble v.hi ∧ IsDouble v.lo ∧ 2 ^ (-1015 : ℤ) ≤ v.hi
      ∧ |v.lo| ≤ 8.47e-5 * v.hi ∧ |v.val - exp x| ≤ 6.5e-20 * v.hi + 30 * η
      ∧ |w.r| ≤ 3.1 * U * v.hi + 11 * η ∧ |w.e| ≤ 8.462e-5 := by
  intro v w
  obtain ⟨e₁, e₂⟩ := quickExpm_err b r₁
  set i := (k / 64 % 64).toNat with hi
  set j := (k % 64).toNat with hj
  have i₁ : (i : ℤ) = k / 64 % 64 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have j₁ : (j : ℤ) = k % 64 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have split : k = 4096 * (k / 4096) + 64 * i + j := by omega
  obtain ⟨a₁, a₂, a₃⟩ := root_near b (k := 6) (j := i) (by norm_num; omega)
  obtain ⟨c₁, c₂, c₃⟩ := root_near b (k := 12) (j := j) (by norm_num; omega)
  set A := exp ((i : ℝ) / 2 ^ 6 * log 2) with hA
  set B := exp ((j : ℝ) / 2 ^ 12 * log 2) with hB
  set m := k / 4096 with hm
  have m₀ : -1012 ≤ m ∧ m ≤ 1012 := by have := abs_le.1 k₁; omega
  set E := (2 : ℝ) ^ m with hE
  have E₀ : 0 < E := by positivity
  have E₁ : (2 : ℝ) ^ (-1012 : ℤ) ≤ E := zpow_le_zpow_right₀ (by norm_num) m₀.1
  -- the true value
  have value : exp x = E * (A * B) * exp (x - k * (log 2 / 4096)) := by
    have e : x = m * log 2 + ((i : ℝ) / 2 ^ 6 * log 2 + (j : ℝ) / 2 ^ 12 * log 2) + (x - k * (log 2 / 4096)) := by
      have : (k : ℝ) = 4096 * (m : ℝ) + 64 * i + j := by exact_mod_cast split
      rw [this]; ring
    conv_lhs => rw [e]
    rw [exp_add, exp_add, exp_add, exp_int_mul_log_two]
  have hU := U_val
  have hη := η_pos
  -- the entries
  set a := b.expTable i with ha
  set c := b.expTable' j with hc
  change a.Near A _ at a₁
  change c.Near B _ at c₁
  have T₀ : 1 ≤ A * B := by nlinarith
  have aA : |a.hi| ≤ 1.000002 * A := (a₁.hi_le (V := A) (by rw [abs_of_pos (exp_pos _)])).trans (by norm_num; linarith)
  have cB : |c.hi| ≤ 1.000002 * B := (c₁.hi_le (V := B) (by rw [abs_of_pos (exp_pos _)])).trans (by norm_num; linarith)
  have hh : |a.hi| * |c.hi| ≤ 1.000005 * (A * B) := by
    calc _ ≤ (1.000002 * A) * (1.000002 * B) := by gcongr
      _ = 1.000004000004 * (A * B) := by ring
      _ ≤ _ := by gcongr; norm_num
  have U₀ := U_pos
  have q₁ : |a.hi * c.hi| ≤ 1.000005 * (A * B) := by rw [abs_mul]; exact hh
  have q₂ : |a.hi * c.lo| ≤ 1.000005 * U * (A * B) := by
    rw [abs_mul]
    calc _ ≤ |a.hi| * (U * |c.hi|) := by gcongr; exact c₁.ok.small
      _ = U * (|a.hi| * |c.hi|) := by ring
      _ ≤ U * (1.000005 * (A * B)) := by gcongr
      _ = _ := by ring
  have q₃ : |a.lo * c.hi| ≤ 1.000005 * U * (A * B) := by
    rw [abs_mul]
    calc _ ≤ (U * |a.hi|) * |c.hi| := by gcongr; exact a₁.ok.small
      _ = U * (|a.hi| * |c.hi|) := by ring
      _ ≤ U * (1.000005 * (A * B)) := by gcongr
      _ = _ := by ring
  have q₄ : |A * B - (a.hi * c.hi + a.hi * c.lo + a.lo * c.hi)| ≤ 30 * (U * U) * (A * B) := by
    have e : A * B - (a.hi * c.hi + a.hi * c.lo + a.lo * c.hi) = a.lo * c.lo - (a.val - A) * B - a.val * (c.val - B) := by
      unfold DD.val; ring
    have w₁ : |a.lo * c.lo| ≤ U * U * (1.000005 * (A * B)) := by
      rw [abs_mul]
      calc _ ≤ (U * |a.hi|) * (U * |c.hi|) := by gcongr; exacts [a₁.ok.small, c₁.ok.small]
        _ = U * U * (|a.hi| * |c.hi|) := by ring
        _ ≤ _ := by gcongr
    have w₂ : |(a.val - A) * B| ≤ 8.05 / 2 ^ 106 :=
      (abs_mul_le a₁.err (by rw [abs_of_pos (exp_pos _)]; exact c₃ : |B| ≤ 2)).trans (by norm_num)
    have w₃ : |a.val * (c.val - B)| ≤ 8.05 / 2 ^ 106 := (abs_mul_le
      ((a₁.val_le (V := 2) (by rw [abs_of_pos (exp_pos _)]; exact a₃)).trans (by norm_num : _ ≤ (2.001 : ℝ))) c₁.err).trans
        (by norm_num)
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [UU_val] at *; linarith
  -- everything times 2^m
  set S := E * (A * B) with hS
  have S₁ : E ≤ S := by rw [hS]; exact le_mul_of_one_le_right E₀.le T₀
  have S₀ : 0 < S := by linarith
  have scale : ∀ {y z : ℝ}, |y| ≤ z * (A * B) → |y * E| ≤ z * S := fun {y z} h => by
    rw [abs_mul, abs_of_pos E₀, hS]
    calc |y| * E ≤ z * (A * B) * E := by gcongr
      _ = _ := by ring
  have g₁ := scale q₁; have g₂ := scale q₂; have g₃ := scale q₃; have g₄ := scale q₄
  -- the scaled entries: the high one exactly
  have a₀ : 1 ≤ |a.hi| + 1e-9 := by
    have := a₁.ok.val_le
    have h := (abs_le.1 a₁.err).1
    have := le_abs_self a.val
    rw [hU] at *; norm_num at h ⊢; linarith [abs_nonneg a.hi]
  have ah : b.rnd (a.hi * E) = a.hi * E := by
    refine b.rnd_eq ?_
    obtain ⟨n, z, hn, -, e⟩ := a₁.ok.hi
    have hz : -54 < z := by
      by_contra hc
      have h₁ : (2 : ℝ) ^ z ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h₂ : |(n : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hn.le
      have h₃ : |a.hi| ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ z)]; gcongr
      norm_num at h₃; linarith
    rw [e, hE, mul_assoc, ← zpow_add₀ (by norm_num)]
    exact ⟨n, z + m, hn, by omega, rfl⟩
  set al := b.rnd (a.lo * E) with hal
  have al₁ : |al - a.lo * E| ≤ η := b.rnd_mul_zpow a₁.ok.lo m
  have dh : IsDouble (a.hi * E) := by rw [← ah]; exact b.rnd_double _
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec dh c₁.ok.hi
  have res : v = ⟨(b.twoProd (a.hi * E) c.hi).hi, b.rnd ((b.twoProd (a.hi * E) c.hi).hi * b.quickExpm r
      + b.rnd (a.hi * E * c.lo + b.rnd (al * c.hi + (b.twoProd (a.hi * E) c.hi).lo)))⟩ := by
    change b.quickExpOf a c m r = _
    unfold Machine.quickExpOf
    dsimp only
    rw [← hE, ah]
  have resP : w = ⟨(b.twoProd (a.hi * E) c.hi).hi, (b.twoProd (a.hi * E) c.hi).hi, b.quickExpm r,
      b.rnd (a.hi * E * c.lo + b.rnd (al * c.hi + (b.twoProd (a.hi * E) c.hi).lo))⟩ := by
    change b.quickExpPartsOf a c m r = _
    unfold Machine.quickExpPartsOf
    dsimp only
    rw [← hE, ah]
  rw [res, resP]
  set p := b.twoProd (a.hi * E) c.hi
  set e := b.quickExpm r
  have g₁' : |a.hi * E * c.hi| ≤ 1.000005 * S := by rw [show a.hi * E * c.hi = a.hi * c.hi * E by ring]; exact g₁
  have g₂' : |a.hi * E * c.lo| ≤ 1.000005 * U * S := by rw [show a.hi * E * c.lo = a.hi * c.lo * E by ring]; exact g₂
  have cB' : |c.hi| ≤ 3 := cB.trans (by linarith)
  have g₃' : |al * c.hi - a.lo * c.hi * E| ≤ η * 3 := by
    rw [show al * c.hi - a.lo * c.hi * E = (al - a.lo * E) * c.hi by ring]; exact abs_mul_le al₁ cB'
  have alc := abs_sub_abs_le_abs_sub (al * c.hi) (a.lo * c.hi * E)
  have pS : |p.hi - S| ≤ 3.0001 * U * S + 4 * η := by
    have h : p.hi - S = (p.hi - a.hi * E * c.hi) - (a.hi * c.lo * E + a.lo * c.hi * E)
        - (A * B - (a.hi * c.hi + a.hi * c.lo + a.lo * c.hi)) * E := by rw [hS]; ring
    rw [h]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))) le_rfl).trans ?_)
    rw [hU] at *; linarith
  have pS' := abs_le.1 pS
  have ηS : η ≤ 1e-18 * S := by
    have e : (2 : ℝ) ^ (-1012 : ℤ) = 2 ^ 63 * η := by
      unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e] at E₁; norm_num at E₁; linarith
  have p₆ : |p.hi| ≤ 1.00001 * S := by have := abs_sub_abs_le_abs_sub p.hi S; rw [abs_of_pos S₀] at this; rw [hU] at pS; linarith
  -- the low sums
  have l₁ := b.rnd_err (al * c.hi + p.lo)
  have l₁' := abs_add_le (al * c.hi) p.lo
  set L₁ := b.rnd (al * c.hi + p.lo)
  have L₁' := abs_sub_abs_le_abs_sub L₁ (al * c.hi + p.lo)
  have l₂ := b.rnd_err (a.hi * E * c.lo + L₁)
  have l₂' := abs_add_le (a.hi * E * c.lo) L₁
  set L₂ := b.rnd (a.hi * E * c.lo + L₁)
  have L₂' := abs_sub_abs_le_abs_sub L₂ (a.hi * E * c.lo + L₁)
  have pe : |p.hi * e| ≤ 1.00001 * S * 8.462e-5 := abs_mul_le p₆ e₂
  have l₃ := b.rnd_err (p.hi * e + L₂)
  have l₃' := abs_add_le (p.hi * e) L₂
  have L₃' := abs_sub_abs_le_abs_sub (b.rnd (p.hi * e + L₂)) (p.hi * e + L₂)
  have size₁ : |L₁| ≤ 2.0001 * U * S + 8 * η := by rw [hU] at *; linarith
  have size₂ : |L₂| ≤ 3.0002 * U * S + 10 * η := by rw [hU] at *; linarith
  have size₃ : |b.rnd (p.hi * e + L₂)| ≤ 8.4622e-5 * S := by rw [hU] at *; linarith
  refine ⟨p₁, b.rnd_double _, ?_, ?_, ?_, ?_, e₂⟩
  · have : (2 : ℝ) ^ (-1015 : ℤ) = 1 / 8 * 2 ^ (-1012 : ℤ) := by
      rw [show (-1015 : ℤ) = -3 + -1012 by norm_num, zpow_add₀ (by norm_num)]; congr 1; norm_num
    change _ ≤ p.hi
    rw [hU] at pS'; linarith [pS'.1]
  · change |b.rnd (p.hi * e + L₂)| ≤ 8.47e-5 * p.hi
    rw [hU] at pS'; linarith [pS'.1]
  · -- against the true value
    set ρ := x - k * (log 2 / 4096)
    have ex : |exp ρ - exp r| ≤ 1.0012 * (8.4615e-5 * U + 2.9e-21) := by
      have d : |ρ - r| ≤ 8.4615e-5 * U + 2.9e-21 := by rw [abs_sub_comm]; exact r₂
      have h₁ := abs_exp_sub_one_le (d := ρ - r) (d.trans (by rw [hU]; norm_num))
      have h₂ := abs_exp_sub_one_le (d := r) (r₁.trans (by norm_num))
      have h₃ : |exp r| ≤ 1.0001 := by
        have := abs_add_le (exp r - 1) 1
        rw [sub_add_cancel, abs_one] at this; linarith
      have e' : exp ρ - exp r = exp r * (exp (ρ - r) - 1) := by rw [mul_sub, ← exp_add]; ring_nf
      rw [e']
      refine (abs_mul_le h₃ h₁).trans ?_
      linarith [abs_nonneg (ρ - r)]
    have w₁ : |(p.hi - S) * e| ≤ (3.0001 * U * S + 4 * η) * 8.462e-5 := abs_mul_le pS e₂
    have w₂ : |S * (e - (exp r - 1))| ≤ S * (8.463e-5 * U + 4.4e-23) := by rw [abs_mul, abs_of_pos S₀]; gcongr
    have w₃ : |S * (exp ρ - exp r)| ≤ S * (1.0012 * (8.4615e-5 * U + 2.9e-21)) := by rw [abs_mul, abs_of_pos S₀]; gcongr
    have sum : (⟨p.hi, b.rnd (p.hi * e + L₂)⟩ : DD ℝ).val - exp x = (b.rnd (p.hi * e + L₂) - (p.hi * e + L₂))
        + (L₂ - (a.hi * E * c.lo + L₁)) + (L₁ - (al * c.hi + p.lo)) + (p.val - a.hi * E * c.hi)
        + (al * c.hi - a.lo * c.hi * E) - (A * B - (a.hi * c.hi + a.hi * c.lo + a.lo * c.hi)) * E
        + (p.hi - S) * e + S * (e - (exp r - 1)) - S * (exp ρ - exp r) := by
      rw [value]; unfold DD.val; rw [hS]; ring
    rw [sum]
    have tri : ∀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ, |c₁ + c₂ + c₃ + c₄ + c₅ - c₆ + c₇ + c₈ - c₉|
        ≤ |c₁| + |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + |c₇| + |c₈| + |c₉| := fun c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ => by
      rw [abs_le]
      constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄, le_abs_self c₅,
        le_abs_self c₆, le_abs_self c₇, le_abs_self c₈, le_abs_self c₉, neg_le_abs c₁, neg_le_abs c₂, neg_le_abs c₃,
        neg_le_abs c₄, neg_le_abs c₅, neg_le_abs c₆, neg_le_abs c₇, neg_le_abs c₈, neg_le_abs c₉]
    refine (tri _ _ _ _ _ _ _ _ _).trans ?_
    change _ ≤ 6.5e-20 * p.hi + 30 * η
    have := pS'.1
    rw [hU] at *
    linarith
  · change |L₂| ≤ 3.1 * U * p.hi + 11 * η
    have := pS'.1
    rw [hU] at *; linarith

/-- **The quick kernel of e^x.** -/
theorem quickExp_all (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 700) :
    IsDouble (b.quickExp x).hi ∧ IsDouble (b.quickExp x).lo ∧ 2 ^ (-1015 : ℤ) ≤ (b.quickExp x).hi
      ∧ |(b.quickExp x).lo| ≤ 8.47e-5 * (b.quickExp x).hi ∧ |(b.quickExp x).val - exp x| ≤ 6.5e-20 * (b.quickExp x).hi + 30 * η
      ∧ |(b.quickExpParts x).r| ≤ 3.1 * U * (b.quickExp x).hi + 11 * η ∧ |(b.quickExpParts x).e| ≤ 8.462e-5 :=
  let ⟨r₁, r₂, k₁⟩ := quickExpRest_err b hx hx'
  quickExpOf_all b r₁ (r₂.trans (by gcongr; norm_num)) (k₁.trans (by norm_num))

theorem ln2Double_near : |((ln2Double : ℚ) : ℝ) - log 2| ≤ 2.33e-17 := by
  have h := ln2Q_err (W := 136) (by norm_num)
  have P : (0 : ℝ) < 2 ^ 136 := by positivity
  have c : |ln2Double * 2 ^ 136 - (ln2Q 136 : ℤ)| ≤ 23299 / 10 ^ 21 * 2 ^ 136 := by decide +kernel
  have c' := (Rat.cast_le (K := ℝ)).2 c
  push_cast [Rat.cast_abs] at c'
  have : |(((ln2Double : ℚ) : ℝ) - log 2) * 2 ^ 136| ≤ 23299 / 10 ^ 21 * 2 ^ 136 + 1 := by
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add c' h))
    congr 1; ring
  rw [abs_mul, abs_of_pos P, ← le_div_iff₀ P] at this
  exact this.trans (by norm_num)

/-- 2^x's rest: the difference is exact, and its product with ln 2 rounds once, where ln 2 is a double. -/
theorem quickExp2Rest_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 1000) :
    |b.quickExp2Rest x| ≤ 8.4615e-5
      ∧ |b.quickExp2Rest x - (x * log 2 - b.quickExp2Steps x * (log 2 / 4096))| ≤ 8.4615e-5 * U + 2.9e-21
      ∧ |b.quickExp2Steps x| ≤ 4145000 := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1 / 10 ^ 60 := by have := η_le_200; norm_num at this ⊢; linarith
  obtain ⟨x₁, x₂⟩ := abs_le.1 hx'
  have near : |x * 4096 - b.quickExp2Steps x| ≤ 1 / 2 :=
    magic_near b (by rw [abs_le]; constructor <;> norm_num <;> linarith)
  unfold Machine.quickExp2Rest
  set k := b.quickExp2Steps x
  obtain ⟨n₁, n₂⟩ := abs_le.1 near
  have kb : |k| ≤ 4145000 := by
    rw [abs_le]; constructor
    · have : (-4145000 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ 4145000 := by linarith
      exact_mod_cast this
  set d : ℝ := (k : ℝ) * (-1 / 4096) + x with hd
  have d₁ : |d| ≤ 1 / 8192 := by rw [hd, abs_le]; constructor <;> linarith
  -- the difference is a multiple of x's last place, and no larger than x or than half a step
  have dd : IsDouble d := by
    rcases eq_or_ne k 0 with z | nz
    · rw [hd, z]; simpa using hx
    have kn : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs nz
    have dk : IsDouble ((k : ℝ) * (1 / 4096)) := by
      refine ⟨k, -12, lt_of_le_of_lt kb (by norm_num), by norm_num, ?_⟩
      norm_num
    have e : d = x - k * (1 / 4096) := by rw [hd]; ring
    have q : |(k : ℝ) * (1 / 4096)| = |(k : ℝ)| / 4096 := by rw [abs_mul]; norm_num; ring
    rw [e] at d₁ ⊢
    refine IsDouble.sub_of_le hx dk ?_ ?_
    · have := abs_sub_abs_le_abs_sub ((k : ℝ) * (1 / 4096)) x
      rw [abs_sub_comm, q] at this; linarith
    · rw [q]; linarith
  rw [b.rnd_eq dd]
  have l₁ := log_two_gt_d9; have l₂ := log_two_lt_d9
  have near₂ := ln2Double_near
  have hiB : |((ln2Double : ℚ) : ℝ)| ≤ 0.69314719 := by
    obtain ⟨m₁, m₂⟩ := abs_le.1 near₂
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have P : |d * ((ln2Double : ℚ) : ℝ)| ≤ 8.46127e-5 := (abs_mul_le d₁ hiB).trans (by norm_num)
  have e₁ := b.rnd_err (d * ((ln2Double : ℚ) : ℝ))
  have e₂ := abs_sub_abs_le_abs_sub (b.rnd (d * ((ln2Double : ℚ) : ℝ))) (d * ((ln2Double : ℚ) : ℝ))
  refine ⟨by rw [hU] at e₁; norm_num at *; linarith, ?_, kb⟩
  have split : b.rnd (d * ((ln2Double : ℚ) : ℝ)) - (x * log 2 - k * (log 2 / 4096))
      = (b.rnd (d * ((ln2Double : ℚ) : ℝ)) - d * ((ln2Double : ℚ) : ℝ)) + d * (((ln2Double : ℚ) : ℝ) - log 2) := by rw [hd]; ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  have := abs_mul_le d₁ near₂
  rw [hU] at *; norm_num at *; linarith

/-- **The quick kernel of 2^x.** -/
theorem quickExp2_all (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 1000) :
    IsDouble (b.quickExp2 x).hi ∧ IsDouble (b.quickExp2 x).lo ∧ 2 ^ (-1015 : ℤ) ≤ (b.quickExp2 x).hi
      ∧ |(b.quickExp2 x).lo| ≤ 8.47e-5 * (b.quickExp2 x).hi
      ∧ |(b.quickExp2 x).val - exp (x * log 2)| ≤ 6.5e-20 * (b.quickExp2 x).hi + 30 * η
      ∧ |(b.quickExp2Parts x).r| ≤ 3.1 * U * (b.quickExp2 x).hi + 11 * η ∧ |(b.quickExp2Parts x).e| ≤ 8.462e-5 :=
  let ⟨r₁, r₂, k₁⟩ := quickExp2Rest_err b hx hx'
  quickExpOf_all b r₁ r₂ k₁

theorem quickExp_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 700) :
    IsDouble (b.quickExp x).hi ∧ IsDouble (b.quickExp x).lo ∧ 2 ^ (-1015 : ℤ) ≤ (b.quickExp x).hi
      ∧ |(b.quickExp x).lo| ≤ 8.47e-5 * (b.quickExp x).hi ∧ |(b.quickExp x).val - exp x| ≤ 6.5e-20 * (b.quickExp x).hi + 30 * η :=
  let ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := quickExp_all b hx hx'
  ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- **In parts**: what `dd_decide_parts` asks of the kernels, the roundings at the size of the rest included. -/
theorem quickExpOf_parts (b : Build) {v : QuickParts ℝ} {y : ℝ} (av : v.a = v.p) (rd : IsDouble v.r) (k₁ : IsDouble v.p)
    (k₃ : 2 ^ (-1015 : ℤ) ≤ v.p) (k₅ : |v.p + b.rnd (v.a * v.e + v.r) - y| ≤ 6.5e-20 * v.p + 30 * η)
    (k₆ : |v.r| ≤ 3.1 * U * v.p + 11 * η) (k₇ : |v.e| ≤ 8.462e-5) :
    IsDouble v.p ∧ IsDouble v.a ∧ IsDouble v.r ∧ |v.e| ≤ 2 ∧ 2 ^ (-1015 : ℤ) ≤ v.p
      ∧ |v.p + (v.a * v.e + v.r) - y| + U * (|v.r| + |v.a * v.e + v.r|) ≤ 8.4e-20 * v.p + 40 * η := by
  have p₀ : 0 < v.p := lt_of_lt_of_le (by positivity) k₃
  have ae : |v.a * v.e| ≤ v.p * 8.462e-5 := by rw [av, abs_mul, abs_of_pos p₀]; gcongr
  have w := abs_add_le (v.a * v.e) v.r
  have l := b.rnd_err (v.a * v.e + v.r)
  have hη := η_pos
  refine ⟨k₁, by rw [av]; exact k₁, rd, by linarith, k₃, ?_⟩
  have e : v.p + (v.a * v.e + v.r) - y = (v.p + b.rnd (v.a * v.e + v.r) - y) - (b.rnd (v.a * v.e + v.r) - (v.a * v.e + v.r)) := by ring
  rw [e]
  have := abs_sub (v.p + b.rnd (v.a * v.e + v.r) - y) (b.rnd (v.a * v.e + v.r) - (v.a * v.e + v.r))
  rw [U_val] at *; linarith

theorem quickExpParts_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 700) :
    let v := b.quickExpParts x
    IsDouble v.p ∧ IsDouble v.a ∧ IsDouble v.r ∧ |v.e| ≤ 2 ∧ 2 ^ (-1015 : ℤ) ≤ v.p
      ∧ |v.p + (v.a * v.e + v.r) - exp x| + U * (|v.r| + |v.a * v.e + v.r|) ≤ 8.4e-20 * v.p + 40 * η :=
  let ⟨k₁, _, k₃, _, k₅, k₆, k₇⟩ := quickExp_all b hx hx'
  quickExpOf_parts b rfl (b.rnd_double _) k₁ k₃ k₅ k₆ k₇
theorem quickExp2Parts_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 1000) :
    let v := b.quickExp2Parts x
    IsDouble v.p ∧ IsDouble v.a ∧ IsDouble v.r ∧ |v.e| ≤ 2 ∧ 2 ^ (-1015 : ℤ) ≤ v.p
      ∧ |v.p + (v.a * v.e + v.r) - exp (x * log 2)| + U * (|v.r| + |v.a * v.e + v.r|) ≤ 8.4e-20 * v.p + 40 * η :=
  let ⟨k₁, _, k₃, _, k₅, k₆, k₇⟩ := quickExp2_all b hx hx'
  quickExpOf_parts b rfl (b.rnd_double _) k₁ k₃ k₅ k₆ k₇

end Libq
