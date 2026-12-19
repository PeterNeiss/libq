module

public import Libq.Ln2
public import Libq.OneInput
public import Libq.Poly
public import Mathlib.Tactic.IntervalCases

/-!
# exp of the double tier

`exp_k` (include/q/math/detail/fp.hpp) for arguments up to 700, at every polynomial size that the tier uses: in every
build the value lies within its bound of exp.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `log2e` and `r_exp`. -/
def log2e : ℚ := 0x171547652b82fe / 2 ^ 52
def rExp : ℚ := 0x163 / 2 ^ 10

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `exp_k::reduce`. -/
def expQuotient (x : α) : ℤ := b.nint (b.rnd (x * (log2e : α)))
def expRest (x : α) : α :=
  b.rnd (-(b.expQuotient x : α) * (ln2Lo : α) + b.rnd (-(b.expQuotient x : α) * (ln2Hi : α) + x))

/-- `exp_k::value`, with `scale_pow2`. -/
def expValue (N : ℕ) (x : α) : α :=
  b.rnd (b.horner (fun k => (((expFit N).at k : ℚ) : α)) (b.expRest x) N 0 * 2 ^ b.expQuotient x)

/-- The bound, `Rel·v + tiny`, and what `fp_attempt` adds with exp's slope. -/
def expBound (Rel v : α) : α := b.rnd (b.prod 10 Rel v + 1 / 2 ^ 500)
def slopeBound (bound x v : α) : α := b.rnd (bound + b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) |v|)
end Machine

/-! ## The fits -/

/-- The first `M` terms of exp's series. -/
def expTaylor (M : ℕ) : List ℚ := (List.range M).map fun k => 1 / (k.factorial : ℚ)

/-- The fit of `N` terms lies within 1.14 of its stated error of exp's Taylor polynomial, relatively. -/
def expCertificate (N : ℕ) : Bool :=
  let t := expTaylor (N + 6)
  let e := scaleP (57 / 50 * dyadic (expFit N).err) t
  let d := addP (expFit N).poly (scaleP (-1) t)
  nonnegOn (addP e d) 8 (-rExp) rExp && nonnegOn (addP e (scaleP (-1) d)) 8 (-rExp) rExp

set_option maxHeartbeats 4000000 in -- ten runs of the certificate in the kernel
theorem expCertificate_holds {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) : expCertificate N = true := by
  interval_cases N <;> decide +kernel

theorem evalP_map_range (f : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    evalP ((List.range n).map f) x = ∑ k ∈ Finset.range n, x ^ k * f k := by
  induction n generalizing f with
  | zero => simp [evalP]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalP, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [pow_zero, one_mul, Function.comp]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring

theorem rExp_val : ((rExp : ℚ) : ℝ) = 355 / 1024 := by norm_num [rExp]

/-- What the Taylor polynomial of `N + 6` terms leaves out. -/
def expRemainder (N : ℕ) : ℚ := rExp ^ (N + 6) * ((N + 6 + 1 : ℕ) / ((N + 6).factorial * (N + 6 : ℕ)))

theorem expFit_facts {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) :
    3 * expRemainder N ≤ 7 / 1000 * dyadic (expFit N).err ∧ 0 < dyadic (expFit N).err
      ∧ dyadic (expFit N).err ≤ 1 / 10000 ∧ (expFit N).doubles = true ∧ (expFit N).poly.length = N := by
  interval_cases N <;> decide +kernel

theorem exp_range {r : ℝ} (hr : |r| ≤ rExp) : 0.707 ≤ exp r ∧ 1 / 1.4144 ≤ exp r ∧ exp r ≤ 1.4144 := by
  have top : exp ((rExp : ℚ) : ℝ) ≤ 1.4144 := by
    have h := exp_bound (x := ((rExp : ℚ) : ℝ)) (by rw [rExp_val]; norm_num [abs_le]) (n := 10) (by norm_num)
    rw [rExp_val] at h ⊢
    have := (abs_le.1 h).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hi : exp r ≤ 1.4144 := (exp_le_exp.2 (le_of_abs_le hr)).trans top
  have lo : 1 / 1.4144 ≤ exp r := by
    have : exp (-((rExp : ℚ) : ℝ)) ≤ exp r := exp_le_exp.2 (neg_le_of_abs_le hr)
    refine le_trans ?_ this
    rw [exp_neg, one_div]; gcongr
  exact ⟨le_trans (by norm_num) lo, lo, hi⟩

/-- **The fit's error**, at most 1.15 times what Sollya states: proved here by the certificate. -/
theorem expFit_err {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {r : ℝ} (hr : |r| ≤ rExp) :
    |evalP (expFit N).poly r - exp r| ≤ 1.15 * ((dyadic (expFit N).err : ℚ) : ℝ) * exp r := by
  obtain ⟨lo, hi⟩ := abs_le.1 hr
  have cert := expCertificate_holds h₁ h₂
  simp only [expCertificate, Bool.and_eq_true] at cert
  have c₁ := nonnegOn_sound cert.1 (x := r) (by push_cast; linarith) hi
  have c₂ := nonnegOn_sound cert.2 (x := r) (by push_cast; linarith) hi
  simp only [evalP_addP, evalP_scaleP] at c₁ c₂
  obtain ⟨f₁, f₂, f₃, -⟩ := expFit_facts h₁ h₂
  have f₁' : ((3 * expRemainder N : ℚ) : ℝ) ≤ ((7 / 1000 * dyadic (expFit N).err : ℚ) : ℝ) := by exact_mod_cast f₁
  have f₂' : (0 : ℝ) < (dyadic (expFit N).err : ℚ) := by exact_mod_cast f₂
  have f₃' : ((dyadic (expFit N).err : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast f₃
  have t := exp_bound (x := r) (hr.trans (by rw [rExp_val]; norm_num)) (n := N + 6) (by omega)
  have e : evalP (expTaylor (N + 6)) r = ∑ m ∈ Finset.range (N + 6), r ^ m / m.factorial := by
    rw [expTaylor, evalP_map_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have rem : |r| ^ (N + 6) * (((N + 6).succ : ℕ) / ((N + 6).factorial * ((N + 6 : ℕ) : ℝ))) ≤ ((expRemainder N : ℚ) : ℝ) := by
    rw [expRemainder, Nat.succ_eq_add_one, Rat.cast_mul, Rat.cast_pow]; push_cast; gcongr
  rw [← e] at t
  have t := abs_le.1 (t.trans rem)
  obtain ⟨x₁, -, -⟩ := exp_range hr
  generalize evalP (expTaylor (N + 6)) r = T at *
  generalize evalP (expFit N).poly r = p at *
  push_cast at f₁' f₃' c₁ c₂
  generalize ((dyadic (expFit N).err : ℚ) : ℝ) = E at *
  generalize ((expRemainder N : ℚ) : ℝ) = τ at *
  have big : 0.707 * E ≤ E * exp r := by nlinarith
  have small : E * T ≤ E * exp r + τ := by nlinarith [t.1, t.2]
  rw [abs_le]
  constructor <;> nlinarith [t.1, t.2]

/-- `exp_k::Rel`, before `up`. -/
def expRel (N : ℕ) : ℚ :=
  (hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 * (14144 / 10000) + dyadic (expFit N).err + u * rExp + 1100 / 2 ^ 86

theorem expRel_facts {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) :
    (hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 ≤ 1 / 10000 ∧ 3 / 2 * u ≤ expRel N ∧ expRel N ≤ 1 / 5000 := by
  interval_cases N <;> decide +kernel

/-- The computed polynomial against exp at the argument it is given. -/
theorem expHorner_err (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {r : ℝ} (hr : |r| ≤ rExp) :
    |b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0 - exp r|
      ≤ ((hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 : ℚ) + 1.15 * ((dyadic (expFit N).err : ℚ) : ℝ) * exp r := by
  obtain ⟨-, h⟩ := horner_err b (c := fun k => (((expFit N).at k : ℚ) : ℝ)) (a := (expFit N).at) (e := fun _ => 0)
    (by unfold rExp; norm_num) le_rfl (fun _ => le_rfl) hr (z' := r) (by simp) N 0 (fun i _ => by simp)
  have e := polyFrom_getD (expFit N).poly r 0
  rw [(expFit_facts h₁ h₂).2.2.2.2, Nat.sub_zero, List.drop_zero] at e
  have e' : polyFrom (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0 = evalP (expFit N).poly r := e
  rw [e'] at h
  have f := expFit_err h₁ h₂ hr
  generalize b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0 = g at *
  calc |g - exp r| = |(g - evalP (expFit N).poly r) + (evalP (expFit N).poly r - exp r)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h f

/-! ## The reduction -/

theorem IsDouble.multiple_of {x : ℝ} (h : IsDouble x) {t : ℤ} (hx : 2 ^ (t + 52) ≤ |x|) : ∃ n : ℤ, x = n * 2 ^ t := by
  obtain ⟨m, e, hm, -, rfl⟩ := h
  have he : t ≤ e := by
    by_contra hc
    have h₁ : (2 : ℝ) ^ e ≤ 2 ^ (t - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₂ : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    have h₃ : (2 : ℝ) ^ (t + 52) = 2 ^ 53 * 2 ^ (t - 1) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e), h₃] at hx
    have : |(m : ℝ)| * 2 ^ e < 2 ^ 53 * 2 ^ (t - 1) := by
      calc |(m : ℝ)| * 2 ^ e ≤ |(m : ℝ)| * 2 ^ (t - 1) := by gcongr
        _ < _ := by gcongr
    linarith
  refine ⟨m * 2 ^ (e - t).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

/-- The reduction of any double up to 2^16. -/
theorem expRest_wide (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 65536) :
    |b.expRest x| ≤ 0.34661 ∧ |x - b.expQuotient x * log 2| ≤ 0.34659
      ∧ |b.expRest x - (x - b.expQuotient x * log 2)|
        ≤ U * 0.34662 + |(b.expQuotient x : ℝ)| * (1 / 77371252455336267181195264) := by
  have hη := η_pos
  have hη' := Build.η_le_U
  have hc : ((log2e : ℚ) : ℝ) = 6497320848556798 / 4503599627370496 := by norm_num [log2e]
  have hHi : ((ln2Hi : ℚ) : ℝ) = 5954088942 / 8589934592 := by norm_num [ln2Hi]
  have hLo : ((ln2Lo : ℚ) : ℝ) = 7382048951581814 / 38685626227668133590597632 := by norm_num [ln2Lo]
  have hl := log_two_near
  have hε : (2 : ℝ) ^ (-86 : ℤ) = 1 / 77371252455336267181195264 := by norm_num
  rw [Rat.cast_add, hε] at hl
  obtain ⟨l₁, l₂⟩ := abs_le.1 hl
  unfold Machine.expRest
  have t₁ := b.rnd_err (x * (log2e : ℚ))
  have t₂ := b.nint_near (b.rnd (x * (log2e : ℚ)))
  change |_ - ((b.expQuotient x : ℤ) : ℝ)| ≤ _ at t₂
  set k := b.expQuotient x
  set t := b.rnd (x * (log2e : ℚ))
  set L := log 2
  rw [abs_mul, hc, abs_of_pos (by norm_num : (0 : ℝ) < 6497320848556798 / 4503599627370496)] at t₁
  have e₁ : |t - x * (6497320848556798 / 4503599627370496)| ≤ 1 / 2 ^ 36 := by
    have := abs_nonneg x; rw [U_val] at *; norm_num at *; linarith
  have k₁ : |(k : ℝ)| ≤ 94549 := by
    calc |(k : ℝ)| = |x * (6497320848556798 / 4503599627370496) + (t - x * (6497320848556798 / 4503599627370496)) - (t - k)| := by
          congr 1; ring
      _ ≤ |x * (6497320848556798 / 4503599627370496)| + |t - x * (6497320848556798 / 4503599627370496)| + |t - k| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 65536 * (6497320848556798 / 4503599627370496) + 1 / 2 ^ 36 + 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6497320848556798 / 4503599627370496)]; gcongr
      _ ≤ _ := by norm_num
  have r₁ : |x - k * L| ≤ 0.34659 := by
    have one : |1 - 6497320848556798 / 4503599627370496 * L| ≤ 1 / 2 ^ 50 := by
      rw [hHi, hLo] at l₁ l₂; rw [abs_le]; norm_num at *; constructor <;> linarith
    have e : 6497320848556798 / 4503599627370496 * (x - k * L)
        = -(t - x * (6497320848556798 / 4503599627370496)) + (t - k) + k * (1 - 6497320848556798 / 4503599627370496 * L) := by
      ring
    have a : |6497320848556798 / 4503599627370496 * (x - k * L)| ≤ 0.50000001 := by
      rw [e]
      calc _ ≤ |-(t - x * (6497320848556798 / 4503599627370496))| + |t - k|
            + |k * (1 - 6497320848556798 / 4503599627370496 * L)| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ 1 / 2 ^ 36 + 1 / 2 + 94549 * (1 / 2 ^ 50) := by rw [abs_neg, abs_mul]; gcongr
        _ ≤ _ := by norm_num
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6497320848556798 / 4503599627370496)] at a
    linarith
  have kε : |k * (L - (ln2Hi : ℚ) - (ln2Lo : ℚ))| ≤ |(k : ℝ)| * (1 / 77371252455336267181195264) := by
    rw [abs_mul]
    have : |L - (ln2Hi : ℚ) - (ln2Lo : ℚ)| ≤ 1 / 77371252455336267181195264 := by rw [abs_le]; constructor <;> linarith
    gcongr
  have kLo : |k * ((ln2Lo : ℚ) : ℝ)| ≤ 0.0001 := by
    rw [abs_mul, hLo, abs_of_pos (by norm_num : (0 : ℝ) < 7382048951581814 / 38685626227668133590597632)]
    calc _ ≤ (94549 : ℝ) * (7382048951581814 / 38685626227668133590597632) := by gcongr
      _ ≤ _ := by norm_num
  have first : b.rnd (-(k : ℝ) * (ln2Hi : ℚ) + x) = -(k : ℝ) * (ln2Hi : ℚ) + x := by
    by_cases h₀ : k = 0
    · rw [h₀]; simpa using b.rnd_eq hx
    · refine b.rnd_eq ?_
      have k₃ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h₀
      have big : (2 : ℝ) ^ (-54 + 52 : ℤ) ≤ |x| := by
        have : |(k : ℝ)| * L ≤ |x| + |x - k * L| := by
          have : |(k : ℝ) * L| ≤ |x| + |x - k * L| := by
            calc |(k : ℝ) * L| = |x - (x - k * L)| := by congr 1; ring
              _ ≤ _ := abs_sub _ _
          rwa [abs_mul, abs_of_pos (by rw [hHi, hLo] at l₁; linarith : 0 < L)] at this
        have : 0.69 ≤ L := by rw [hHi, hLo] at l₁; linarith
        norm_num; nlinarith
      obtain ⟨n, hn⟩ := hx.multiple_of big
      have e : -(k : ℝ) * (ln2Hi : ℚ) + x = ((n - k * 12486629532893184 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
        rw [hn, hHi]; push_cast; norm_num; ring
      have small : |-(k : ℝ) * (ln2Hi : ℚ) + x| ≤ 1 / 2 := by
        have : -(k : ℝ) * (ln2Hi : ℚ) + x
            = (x - k * L) + k * (L - (ln2Hi : ℚ) - (ln2Lo : ℚ)) + k * ((ln2Lo : ℚ) : ℝ) := by ring
        rw [this]
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        linarith
      rw [e] at small ⊢
      refine isDouble_of_le ?_ (by norm_num)
      have z : (2 : ℝ) ^ (-54 : ℤ) = 1 / 18014398509481984 := by norm_num
      rw [abs_mul, z, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 18014398509481984)] at small
      have : ((|n - k * 12486629532893184| : ℤ) : ℝ) ≤ ((2 ^ 53 : ℤ) : ℝ) := by
        rw [Int.cast_abs]; norm_num at small ⊢; linarith
      exact_mod_cast this
  rw [first]
  have w₀ : -(k : ℝ) * (ln2Lo : ℚ) + (-(k : ℝ) * (ln2Hi : ℚ) + x) = (x - k * L) + k * (L - (ln2Hi : ℚ) - (ln2Lo : ℚ)) := by
    ring
  rw [w₀]
  set δ := k * (L - (ln2Hi : ℚ) - (ln2Lo : ℚ))
  have w₁ := b.rnd_err ((x - k * L) + δ)
  have w₃ : |(x - k * L) + δ| ≤ 0.3466 := (abs_add_le _ _).trans (by linarith)
  set rc := b.rnd ((x - k * L) + δ)
  refine ⟨?_, r₁, ?_⟩
  · calc |rc| = |((x - k * L) + δ) + (rc - ((x - k * L) + δ))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [U_val] at *; linarith
  · calc |rc - (x - k * L)| = |(rc - ((x - k * L) + δ)) + δ| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [U_val] at *; linarith

theorem expRest_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 746) :
    |b.expRest x| ≤ 0.34661 ∧ |(b.expQuotient x : ℝ)| ≤ 1077
      ∧ |b.expRest x - (x - b.expQuotient x * log 2)| ≤ ((u * rExp + 1100 / 2 ^ 86 : ℚ) : ℝ) := by
  obtain ⟨h₁, h₂, h₃⟩ := expRest_wide b hx (hx'.trans (by norm_num))
  have l := log_two_gt_d9
  have k₁ : |(b.expQuotient x : ℝ)| ≤ 1077 := by
    have : |(b.expQuotient x : ℝ) * log 2| ≤ |x| + |x - b.expQuotient x * log 2| := by
      calc _ = |x - (x - b.expQuotient x * log 2)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_pos (by linarith : 0 < log 2)] at this
    nlinarith [abs_nonneg (b.expQuotient x : ℝ)]
  refine ⟨h₁, k₁, h₃.trans ?_⟩
  push_cast; rw [u_cast, rExp_val, U_val]; norm_num; linarith

end Libq
