module

public import Libq.ExpKernel
public import Mathlib.Data.Int.Log

/-!
# log of the double tier

`log_k::value` (include/q/math/detail/fp.hpp) for positive doubles, at every polynomial size that the tier uses: in every
build the value lies within its bound of log.
-/

@[expose] public section

namespace Libq
open Real Finset

/-! ## The code -/

/-- `sqrt_half`, and `f_max`. -/
def sqrtHalf : ℚ := 0x16a09e667f3bcd / 2 ^ 53
def fMax : ℚ := 1716 / 10000
def zLog : ℚ := fMax ^ 2

variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α]

/-- `mantissa`: `x = m·2^e` with `m` from √½ to √2. -/
def logExp (x : α) : ℤ := let e := Int.log 2 x + 1; if x / 2 ^ e < (sqrtHalf : α) then e - 1 else e
def logMant (x : α) : α := x / 2 ^ logExp x

namespace Machine
variable (b : Machine α)

/-- `log_k::value`. -/
def logValue (N : ℕ) (x : α) : α :=
  let e : α := logExp x
  let m := logMant x
  let f := b.rnd (b.rnd (m - 1) / b.rnd (m + 1))
  let logm := b.rnd (2 * f * b.horner (fun k => (((atanhFit N).at k : ℚ) : α)) (b.rnd (f * f)) N 0)
  b.rnd (e * (ln2Lo : α) + b.rnd (e * (ln2Hi : α) + logm))
end Machine

/-! ## The fits -/

/-- The first `M` terms of atanh(f)/f in f². -/
def atanhTaylor (M : ℕ) : List ℚ := (List.range M).map fun k => 1 / ((2 * k + 1 : ℕ) : ℚ)

def atanhCertificate (N : ℕ) : Bool :=
  let t := atanhTaylor (2 * N + 4)
  let e := scaleP (57 / 50 * dyadic (atanhFit N).err) t
  let d := addP (atanhFit N).poly (scaleP (-1) t)
  nonnegOn (addP e d) 8 0 zLog && nonnegOn (addP e (scaleP (-1) d)) 8 0 zLog

set_option maxHeartbeats 4000000 in
theorem atanhCertificate_holds {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) : atanhCertificate N = true := by
  interval_cases N <;> decide +kernel

theorem atanhFit_facts {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) :
    5 / 4 * zLog ^ (2 * N + 4) ≤ 5 / 1000 * dyadic (atanhFit N).err ∧ 0 < dyadic (atanhFit N).err
      ∧ dyadic (atanhFit N).err ≤ 1 / 10000 ∧ (atanhFit N).doubles = true ∧ (atanhFit N).poly.length = N := by
  interval_cases N <;> decide +kernel

/-- `2f` times the fit against ln((1+f)/(1−f)): relatively at most 1.15 times what Sollya states. -/
theorem atanhFit_err {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {f : ℝ} (hf : |f| ≤ fMax) :
    |2 * f * evalP (atanhFit N).poly (f ^ 2) - log ((1 + f) / (1 - f))|
      ≤ |log ((1 + f) / (1 - f))| * (1.15 * ((dyadic (atanhFit N).err : ℚ) : ℝ)) ∧ 2 * |f| ≤ |log ((1 + f) / (1 - f))|
      ∧ |log ((1 + f) / (1 - f))| ≤ 2 * |f| * 1.011 := by
  have F : ((fMax : ℚ) : ℝ) = 0.1716 := by norm_num [fMax]
  have hf' := hf
  rw [F] at hf'
  have z₀ : 0 ≤ f ^ 2 := sq_nonneg f
  have z₁ : f ^ 2 ≤ ((zLog : ℚ) : ℝ) := by rw [zLog, Rat.cast_pow, ← sq_abs]; gcongr
  have cert := atanhCertificate_holds h₁ h₂
  simp only [atanhCertificate, Bool.and_eq_true] at cert
  have c₁ := nonnegOn_sound cert.1 (x := f ^ 2) (by simpa using z₀) z₁
  have c₂ := nonnegOn_sound cert.2 (x := f ^ 2) (by simpa using z₀) z₁
  simp only [evalP_addP, evalP_scaleP] at c₁ c₂
  obtain ⟨g₁, g₂, g₃, -⟩ := atanhFit_facts h₁ h₂
  have g₁' : ((5 / 4 * zLog ^ (2 * N + 4) : ℚ) : ℝ) ≤ ((5 / 1000 * dyadic (atanhFit N).err : ℚ) : ℝ) := by exact_mod_cast g₁
  have g₂' : (0 : ℝ) < (dyadic (atanhFit N).err : ℚ) := by exact_mod_cast g₂
  have g₃' : ((dyadic (atanhFit N).err : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast g₃
  have eT : ∀ M, 2 * atanhSum M f = 2 * f * evalP (atanhTaylor M) (f ^ 2) := fun M => by
    rw [atanhTaylor, evalP_map_range, atanhSum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← pow_mul]; push_cast; ring
  have t := log_sub_atanhSum (2 * N + 4) (x := f) (by linarith)
  rw [eT] at t
  have rem : 2 * |f| ^ (2 * (2 * N + 4) + 1) / (1 - |f|) ≤ 2 * |f| * ((5 / 4 * zLog ^ (2 * N + 4) : ℚ) : ℝ) := by
    rw [div_le_iff₀ (by linarith), pow_succ, pow_mul, sq_abs]; push_cast
    have p : (f ^ 2) ^ (2 * N + 4) ≤ ((zLog : ℚ) : ℝ) ^ (2 * N + 4) := by gcongr
    have p₀ : 0 ≤ (f ^ 2) ^ (2 * N + 4) := by positivity
    calc 2 * ((f ^ 2) ^ (2 * N + 4) * |f|) = 2 * |f| * (f ^ 2) ^ (2 * N + 4) := by ring
      _ ≤ 2 * |f| * (5 / 4 * ((zLog : ℚ) : ℝ) ^ (2 * N + 4) * (1 - |f|)) := by
        gcongr
        have : 1 ≤ 5 / 4 * (1 - |f|) := by linarith
        nlinarith
      _ = _ := by ring
  push_cast at g₁' g₃' c₁ c₂ rem
  have range : 2 * |f| ≤ |log ((1 + f) / (1 - f))| ∧ |log ((1 + f) / (1 - f))| ≤ 2 * |f| * 1.011 := by
    -- 2f + 2f³/3, and the rest is smaller than the second term
    have t₂ := log_sub_atanhSum 2 (x := f) (by linarith)
    have two : 2 * atanhSum 2 f = 2 * f * (1 + f ^ 2 / 3) := by simp [atanhSum, sum_range_succ]; ring
    have five : 2 * |f| ^ (2 * 2 + 1) / (1 - |f|) ≤ 2 * |f| * (f ^ 2 * 0.0356) := by
      rw [div_le_iff₀ (by linarith), ← sq_abs]
      have : |f| ^ 2 ≤ 0.1716 ^ 2 := by gcongr
      have h : |f| ^ 2 ≤ 0.0356 * (1 - |f|) := by linarith
      have h₀ : 0 ≤ 2 * |f| * |f| ^ 2 := by positivity
      calc 2 * |f| ^ (2 * 2 + 1) = 2 * |f| * |f| ^ 2 * |f| ^ 2 := by ring
        _ ≤ 2 * |f| * |f| ^ 2 * (0.0356 * (1 - |f|)) := by gcongr
        _ = _ := by ring
    rw [two] at t₂
    have m : |2 * f * (1 + f ^ 2 / 3)| = 2 * |f| * (1 + f ^ 2 / 3) := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : 0 < 1 + f ^ 2 / 3)]
    have z₂ : f ^ 2 ≤ 0.0295 := by rw [← sq_abs]; calc |f| ^ 2 ≤ 0.1716 ^ 2 := by gcongr
                                                   _ ≤ _ := by norm_num
    have a₁ := abs_sub_abs_le_abs_sub (2 * f * (1 + f ^ 2 / 3)) (log ((1 + f) / (1 - f)))
    have a₂ := abs_sub_abs_le_abs_sub (log ((1 + f) / (1 - f))) (2 * f * (1 + f ^ 2 / 3))
    rw [abs_sub_comm] at a₁
    rw [m] at a₁ a₂
    have F₀ : 0 ≤ |f| * f ^ 2 := by positivity
    have F₁ : |f| * f ^ 2 ≤ |f| * 0.0295 := by gcongr
    have := t₂.trans five
    constructor <;> nlinarith [abs_nonneg f]
  refine ⟨?_, range⟩
  set L := log ((1 + f) / (1 - f))
  set E := ((dyadic (atanhFit N).err : ℚ) : ℝ)
  set T := evalP (atanhTaylor (2 * N + 4)) (f ^ 2)
  set p := evalP (atanhFit N).poly (f ^ 2)
  have tr : |L - 2 * f * T| ≤ 2 * |f| * (5 / 1000 * E) := t.trans (rem.trans (mul_le_mul_of_nonneg_left g₁' (by positivity)))
  have small : 2 * |f| * (5 / 1000 * E) ≤ |L| * (5 / 1000 * E) := mul_le_mul_of_nonneg_right range.1 (by positivity)
  have ET : 0 ≤ E * T := by linarith
  have T₀ : 0 ≤ T := nonneg_of_mul_nonneg_right ET g₂'
  have d : |p - T| ≤ 1.14 * E * T := by rw [abs_le]; constructor <;> linarith
  have fT : 2 * |f| * T ≤ |L| * 1.0001 := by
    have : |2 * f * T| ≤ |L| + |L - 2 * f * T| := by
      calc _ = |L - (L - 2 * f * T)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg T₀] at this
    have : |L| * (5 / 1000 * E) ≤ |L| * 0.0001 := by gcongr; linarith
    linarith
  calc |2 * f * p - L| = |2 * f * (p - T) - (L - 2 * f * T)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ 2 * |f| * (1.14 * E * T) + |L| * (5 / 1000 * E) := by
      rw [abs_mul, abs_mul, abs_two]; exact add_le_add (by gcongr) (tr.trans small)
    _ = 1.14 * E * (2 * |f| * T) + |L| * (5 / 1000 * E) := by ring
    _ ≤ 1.14 * E * (|L| * 1.0001) + |L| * (5 / 1000 * E) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg L) g₂'.le]

/-! ## The kernel -/

/-- `log_k::Rel`, before `up`. -/
def logHornerErr (N : ℕ) : ℚ := (hornerBound (atanhFit N).at (fun _ => 0) zLog (10001 / 10000 * u) N 0).2
def logRel (N : ℕ) : ℚ :=
  logHornerErr N + dyadic (atanhFit N).err + u + 2 * u / (1 - zLog) + 2 * u + 3 / 2 ^ 86

theorem logRel_facts {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) :
    0 ≤ logHornerErr N ∧ logHornerErr N ≤ 1 / 10000 ∧ logRel N ≤ 1 / 5000 := by
  interval_cases N <;> decide +kernel

/-- `x = m·2^e` with `m` a double from √½ to √2. -/
theorem logMant_spec {x : ℝ} (h₀ : 0 < x) (hx : IsDouble x) :
    IsDouble (logMant x) ∧ 0.7071067 ≤ logMant x ∧ logMant x ≤ 1.4142136 ∧ x = logMant x * 2 ^ logExp x := by
  have s : ((sqrtHalf : ℚ) : ℝ) = 6369051672525773 / 9007199254740992 := by norm_num [sqrtHalf]
  have l₁ := Int.zpow_log_le_self (b := 2) (by norm_num) h₀
  have l₂ := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x
  push_cast at l₁ l₂
  have e : x = logMant x * 2 ^ logExp x := by unfold logMant; field_simp
  have range : 0.7071067 ≤ logMant x ∧ logMant x ≤ 1.4142136 := by
    unfold logMant logExp
    dsimp only
    set n := Int.log 2 x
    have p : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have q : (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 := by rw [zpow_add₀ (by norm_num)]; norm_num
    have r₁ : 1 / 2 ≤ x / 2 ^ (n + 1) := by rw [le_div_iff₀ p, q]; linarith
    have r₂ : x / 2 ^ (n + 1) < 1 := by rw [div_lt_one p]; exact l₂
    rw [s]
    split_ifs with h
    · have : x / 2 ^ (n + 1 - 1) = 2 * (x / 2 ^ (n + 1)) := by rw [add_sub_cancel_right, q]; field_simp
      rw [this]; constructor <;> norm_num at * <;> linarith
    · constructor <;> norm_num at * <;> linarith
  refine ⟨?_, range.1, range.2, e⟩
  obtain ⟨M, t, hM, ht, rfl⟩ := hx
  refine ⟨M, t - logExp (M * 2 ^ t : ℝ), hM, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : logMant (M * 2 ^ t : ℝ) = M * 2 ^ (t - logExp (M * 2 ^ t : ℝ)) := by
      unfold logMant; rw [zpow_sub₀ (by norm_num)]; ring
    have b₁ : (2 : ℝ) ^ (t - logExp (M * 2 ^ t : ℝ)) ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b₂ : (M : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (le_abs_self M).trans hM.le
    have : logMant (M * 2 ^ t : ℝ) ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by rw [this]; gcongr
    norm_num at this; linarith [range.1]
  · unfold logMant; rw [zpow_sub₀ (by norm_num)]; ring

/-- ln of nearby arguments. -/
theorem abs_log_le {δ : ℝ} (h : |δ| ≤ 1 / 1000) : |log (1 + δ)| ≤ 1.0011 * |δ| := by
  have := abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith) 0
  rw [abs_neg, sub_neg_eq_add, range_zero, sum_empty, zero_add, zero_add, pow_one] at this
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg δ]

set_option maxHeartbeats 1000000 in
/-- The rounded quotient `f` of m − 1 and m + 1 against the exact one, `g`, and ln m from that. -/
theorem logFrac_err (b : Build) {m : ℝ} (hm : IsDouble m) (m₁ : 0.7071067 ≤ m) (m₂ : m ≤ 1.4142136) :
    let d := b.rnd (m + 1)
    let f := b.rnd (b.rnd (m - 1) / d)
    let g := (m - 1) / (m + 1)
    b.rnd (m - 1) = m - 1 ∧ (∃ n : ℤ, m - 1 = n * 2 ^ (-53 : ℤ)) ∧ |d - (m + 1)| ≤ U * (m + 1) ∧ 1.7 ≤ d ∧ d ≤ 2.5
      ∧ |g| ≤ 0.171574 ∧ |f - g| ≤ 2.001 * U * |g| ∧ |f| ≤ ((fMax : ℚ) : ℝ) ∧ log m = log ((1 + g) / (1 - g)) := by
  intro d' f g'
  have hU := U_val
  have F : ((fMax : ℚ) : ℝ) = 0.1716 := by norm_num [fMax]
  -- m − 1 is exact
  obtain ⟨n, hn⟩ := hm.multiple_of (t := -53) (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
  have z : (2 : ℝ) ^ (-53 : ℤ) = 1 / 9007199254740992 := by norm_num
  have ex : b.rnd (m - 1) = m - 1 := by
    have e : m - 1 = ((n - 9007199254740992 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by rw [hn, z]; push_cast; ring
    rw [e]
    refine b.rnd_eq (isDouble_of_le ?_ (by norm_num))
    rw [z] at hn
    have : (n : ℝ) ≤ ((2 ^ 54 : ℤ) : ℝ) := by push_cast; linarith
    have a : n ≤ 2 ^ 54 := by exact_mod_cast this
    have : ((0 : ℤ) : ℝ) ≤ n := by push_cast; linarith
    have c : 0 ≤ n := by exact_mod_cast this
    rw [abs_le]; constructor <;> omega
  -- the quotient, within 2U of itself
  obtain ⟨d₁, d₂⟩ := b.rnd_between (x := m + 1) ((zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (by linarith))
  set d := b.rnd (m + 1) with hd
  have d₀ : 1.7 ≤ d := by rw [hU] at d₁; linarith
  set g := (m - 1) / (m + 1) with hg
  have gm : g * (m + 1) = m - 1 := by rw [hg]; field_simp
  have g₁ : |g| ≤ 0.171574 := by
    rw [hg, abs_div, abs_of_pos (by linarith : 0 < m + 1), div_le_iff₀ (by linarith), abs_le]; constructor <;> linarith
  have q₁ : |(m - 1) / d - g| ≤ 1.0001 * U * |g| := by
    have e : (m - 1) / d - g = g * (((m + 1) - d) / d) := by rw [← gm]; field_simp
    rw [e, abs_mul, mul_comm]
    have : |((m + 1) - d) / d| ≤ 1.0001 * U := by
      rw [abs_div, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith), abs_le]
      rw [hU] at *; constructor <;> linarith
    gcongr
  have f₁ : |f - g| ≤ 2.001 * U * |g| := by
    have fe : f = b.rnd ((m - 1) / d) := by change b.rnd (b.rnd (m - 1) / d) = _; rw [ex]
    by_cases h0 : m - 1 = 0
    · have : g = 0 := by rw [hg, h0, zero_div]
      rw [fe, h0, zero_div, b.rnd_eq isDouble_zero, this]; simp
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(m - 1) / d| := by
      have : (1 : ℝ) ≤ |((n - 9007199254740992 : ℤ) : ℝ)| := by
        have : n - 9007199254740992 ≠ 0 := fun h => h0 (by
          have : (n : ℝ) = 9007199254740992 := by exact_mod_cast (by omega : n = 9007199254740992)
          rw [hn, z, this]; norm_num)
        exact_mod_cast Int.one_le_abs this
      have e : m - 1 = ((n - 9007199254740992 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by rw [hn, z]; push_cast; ring
      rw [abs_div, abs_of_pos (by linarith : 0 < d), le_div_iff₀ (by linarith), e, abs_mul, z,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9007199254740992)]
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have w : (2 : ℝ) ^ (-60 : ℤ) = 1 / 1152921504606846976 := by norm_num
      have : d ≤ 2.5 := by rw [hU] at d₂; linarith
      calc (2 : ℝ) ^ (-1022 : ℤ) * d ≤ 1 / 1152921504606846976 * 2.5 := by rw [← w]; gcongr
        _ ≤ 1 * (1 / 9007199254740992) := by norm_num
        _ ≤ _ := by gcongr
    have r := b.rnd_err_normal big
    rw [fe]
    have : |(m - 1) / d| ≤ |g| + |(m - 1) / d - g| := by
      calc _ = |g + ((m - 1) / d - g)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    calc _ = |(b.rnd ((m - 1) / d) - (m - 1) / d) + ((m - 1) / d - g)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by have := abs_nonneg g
                  rw [hU] at *; linarith
  have fF : |f| ≤ ((fMax : ℚ) : ℝ) := by
    rw [F]
    calc |f| = |g + (f - g)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at f₁; linarith
  have fF' := fF
  rw [F] at fF'
  have lm : log m = log ((1 + g) / (1 - g)) := by
    congr 1
    have : 1 - g ≠ 0 := by have := (abs_le.1 g₁).2; linarith
    rw [eq_div_iff this]; linarith
  refine ⟨ex, ⟨n - 9007199254740992, by rw [hn, z]; push_cast; ring⟩, ?_, d₀, ?_, g₁, f₁, fF, lm⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [hU] at d₂; linarith

set_option maxHeartbeats 1000000 in
/-- ln m from the rounded quotient and polynomial, relatively. -/
theorem logm_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {m : ℝ} (hm : IsDouble m) (m₁ : 0.7071067 ≤ m)
    (m₂ : m ≤ 1.4142136) :
    let f := b.rnd (b.rnd (m - 1) / b.rnd (m + 1))
    |b.rnd (2 * f * b.horner (fun k => (((atanhFit N).at k : ℚ) : ℝ)) (b.rnd (f * f)) N 0) - log m|
      ≤ |log m| * (1.001 * ((logHornerErr N : ℚ) : ℝ) + 1.151 * ((dyadic (atanhFit N).err : ℚ) : ℝ) + 3.07 * U) + η
      ∧ |log m| ≤ 0.347 := by
  intro f
  have hη := η_pos
  have hU := U_val
  have F : ((fMax : ℚ) : ℝ) = 0.1716 := by norm_num [fMax]
  obtain ⟨ex, -, -, d₀, -, g₁, f₁, fF, lm⟩ := logFrac_err b hm m₁ m₂
  change |f - (m - 1) / (m + 1)| ≤ _ at f₁
  change |f| ≤ _ at fF
  set g := (m - 1) / (m + 1)
  have fF' := fF
  rw [F] at fF'
  obtain ⟨p₁, p₂, p₃⟩ := atanhFit_err h₁ h₂ fF
  obtain ⟨-, p₄, p₅⟩ := atanhFit_err h₁ h₂ (f := g) (by rw [F]; linarith)
  rw [← lm] at p₄ p₅
  set Lf := log ((1 + f) / (1 - f))
  have move : |Lf - log m| ≤ 2.066 * U * |log m| := by
    have a := abs_le.1 fF'; have c := abs_le.1 g₁
    set δ := 2 * (f - g) / ((1 - f) * (1 + g)) with hδ
    have den : 0.97 ≤ (1 - f) * (1 + g) := by
      have e : (1 - f) * (1 + g) = 1 - (f - g) - g * g - (f - g) * g := by ring
      have : g * g ≤ 0.02944 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg g]
      have s : |f - g| ≤ 0.0001 := by rw [hU] at f₁; linarith
      have t : |(f - g) * g| ≤ 0.0001 * 0.171574 := by rw [abs_mul]; gcongr
      have := abs_le.1 s; have := abs_le.1 t
      rw [e]; linarith [this.1, this.2]
    have δ₁ : |δ| ≤ 4.1259 * U * |g| := by
      rw [hδ, abs_div, abs_mul, abs_two, abs_of_pos (by linarith : 0 < (1 - f) * (1 + g)), div_le_iff₀ (by linarith)]
      have Ug : 0 ≤ U * |g| := mul_nonneg U_pos.le (abs_nonneg g)
      calc 2 * |f - g| ≤ 4.1259 * U * |g| * 0.97 := by linarith
        _ ≤ _ := by gcongr
    have e : Lf - log m = log (1 + δ) := by
      rw [lm, ← log_div (by have : 0 < (1 + f) / (1 - f) := div_pos (by linarith) (by linarith)
                            exact this.ne')
        (by have : 0 < (1 + g) / (1 - g) := div_pos (by linarith) (by linarith)
            exact this.ne')]
      congr 1
      have : 1 - f ≠ 0 := by linarith
      have : 1 - g ≠ 0 := by linarith
      have : 1 + g ≠ 0 := by linarith
      rw [hδ]; field_simp; ring
    have g₀ := abs_nonneg g
    rw [e]
    refine (abs_log_le (by rw [hU] at δ₁; linarith)).trans ?_
    rw [hU] at *; linarith
  -- the polynomial at the rounded square
  have zv : ((zLog : ℚ) : ℝ) = 0.1716 ^ 2 := by rw [zLog, Rat.cast_pow, F]
  have sq₁ : |f * f| ≤ ((zLog : ℚ) : ℝ) := by rw [abs_mul, zv, ← sq]; gcongr
  have sq₂ : |b.rnd (f * f) - f * f| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * ((zLog : ℚ) : ℝ) := by
    have r := b.rnd_err (f * f)
    have := Build.η_le_U
    rw [Rat.cast_mul, u_cast]; push_cast
    rw [zv] at sq₁ ⊢; rw [U_val] at *; linarith
  obtain ⟨-, ho⟩ := horner_err b (c := fun k => (((atanhFit N).at k : ℚ) : ℝ)) (a := (atanhFit N).at) (e := fun _ => 0)
    (by unfold zLog fMax; norm_num) (by unfold u; norm_num) (fun _ => le_rfl) sq₁ sq₂ N 0 (fun i _ => by simp)
  have eP := polyFrom_getD (atanhFit N).poly (f * f) 0
  rw [(atanhFit_facts h₁ h₂).2.2.2.2, Nat.sub_zero, List.drop_zero] at eP
  have eP' : polyFrom (fun k => (((atanhFit N).at k : ℚ) : ℝ)) (f * f) N 0 = evalP (atanhFit N).poly (f ^ 2) := by
    rw [sq]; exact eP
  rw [eP'] at ho
  change |b.horner _ _ N 0 - _| ≤ ((logHornerErr N : ℚ) : ℝ) at ho
  have E₀ : (0 : ℝ) ≤ ((logHornerErr N : ℚ) : ℝ) := by exact_mod_cast (logRel_facts h₁ h₂).1
  have E₁ : ((logHornerErr N : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast (logRel_facts h₁ h₂).2.1
  have D₀ : (0 : ℝ) < (dyadic (atanhFit N).err : ℚ) := by exact_mod_cast (atanhFit_facts h₁ h₂).2.1
  have D₁ : ((dyadic (atanhFit N).err : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast (atanhFit_facts h₁ h₂).2.2.1
  push_cast at E₁ D₁
  set h := b.horner (fun k => (((atanhFit N).at k : ℚ) : ℝ)) (b.rnd (f * f)) N 0
  set P := evalP (atanhFit N).poly (f ^ 2)
  set E := ((logHornerErr N : ℚ) : ℝ)
  set D := ((dyadic (atanhFit N).err : ℚ) : ℝ)
  set L := log m
  have L₀ := abs_nonneg L
  have LfL : |Lf| ≤ |L| * 1.0001 := by
    calc |Lf| = |L + (Lf - L)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at move; linarith
  have w₁ : |2 * f * h - L| ≤ |L| * (1.0001 * E + 1.1502 * D + 2.066 * U) := by
    calc |2 * f * h - L| = |2 * f * (h - P) + (2 * f * P - Lf) + (Lf - L)| := by congr 1; ring
      _ ≤ |2 * f * (h - P)| + |2 * f * P - Lf| + |Lf - L| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ |Lf| * E + |Lf| * (1.15 * D) + 2.066 * U * |L| := by
        rw [abs_mul, abs_mul, abs_two]; gcongr
      _ ≤ |L| * 1.0001 * E + |L| * 1.0001 * (1.15 * D) + 2.066 * U * |L| := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg L₀ D₀.le]
  have r := b.rnd_err (2 * f * h)
  have w₂ : |2 * f * h| ≤ |L| * 1.001 := by
    have : |L| * (1.0001 * E + 1.1502 * D + 2.066 * U) ≤ |L| * 0.001 := by gcongr; rw [hU]; linarith
    calc |2 * f * h| = |L + (2 * f * h - L)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  refine ⟨?_, by linarith⟩
  calc _ = |(b.rnd (2 * f * h) - 2 * f * h) + (2 * f * h - L)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (U * (|L| * 1.001) + η) + |L| * (1.0001 * E + 1.1502 * D + 2.066 * U) := by
      refine add_le_add (r.trans ?_) w₁
      have := U_pos; gcongr
    _ ≤ _ := by nlinarith [mul_nonneg L₀ E₀, mul_nonneg L₀ D₀.le, mul_nonneg L₀ U_pos.le]

/-- **The kernel against log** at the positive double that it is given. -/
theorem logValue_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {x : ℝ} (hx : IsDouble x) (h₀ : 0 < x) :
    |b.logValue N x - log x| ≤ 1.17 * ((logRel N : ℚ) : ℝ) * |b.logValue N x| + 5 * η := by
  obtain ⟨hm, m₁, m₂, e⟩ := logMant_spec h₀ hx
  obtain ⟨l, small⟩ := logm_err b h₁ h₂ hm m₁ m₂
  obtain ⟨E₀, -, R₁⟩ := logRel_facts h₁ h₂
  have hη := η_pos
  have hU := U_val
  have hl := abs_le.1 log_two_near
  have hε : (2 : ℝ) ^ (-86 : ℤ) = 1 / 77371252455336267181195264 := by norm_num
  rw [Rat.cast_add, hε] at hl
  have l₂ := log_two_gt_d9
  have E₀' : (0 : ℝ) ≤ ((logHornerErr N : ℚ) : ℝ) := by exact_mod_cast E₀
  have D₀ : (0 : ℝ) < (dyadic (atanhFit N).err : ℚ) := by exact_mod_cast (atanhFit_facts h₁ h₂).2.1
  have R₁' : ((logRel N : ℚ) : ℝ) ≤ ((1 / 5000 : ℚ) : ℝ) := by exact_mod_cast R₁
  have rel : ((logHornerErr N : ℚ) : ℝ) + ((dyadic (atanhFit N).err : ℚ) : ℝ) + 5.06 * U
      + 3 * (1 / 77371252455336267181195264) ≤ ((logRel N : ℚ) : ℝ) := by
    have z : (506 / 100 * u : ℚ) ≤ u + 2 * u / (1 - zLog) + 2 * u := by decide +kernel
    have z' : ((506 / 100 * u : ℚ) : ℝ) ≤ ((u + 2 * u / (1 - zLog) + 2 * u : ℚ) : ℝ) := by exact_mod_cast z
    rw [logRel]
    have : ((logHornerErr N + dyadic (atanhFit N).err + u + 2 * u / (1 - zLog) + 2 * u + 3 / 2 ^ 86 : ℚ) : ℝ)
        = ((logHornerErr N : ℚ) : ℝ) + ((dyadic (atanhFit N).err : ℚ) : ℝ)
          + ((u + 2 * u / (1 - zLog) + 2 * u : ℚ) : ℝ) + 3 * (1 / 77371252455336267181195264) := by push_cast; norm_num; ring
    rw [this]
    rw [Rat.cast_mul, u_cast] at z'
    push_cast at z' ⊢
    linarith
  push_cast at R₁'
  unfold Machine.logValue
  dsimp only at l ⊢
  set m := logMant x
  set k := logExp x
  set y := b.rnd (2 * b.rnd (b.rnd (m - 1) / b.rnd (m + 1))
    * b.horner (fun k => (((atanhFit N).at k : ℚ) : ℝ))
      (b.rnd (b.rnd (b.rnd (m - 1) / b.rnd (m + 1)) * b.rnd (b.rnd (m - 1) / b.rnd (m + 1)))) N 0)
  have yd : IsDouble y := b.rnd_double _
  set L := log m
  have ex : log x = k * log 2 + L := by
    rw [e, log_mul (by linarith) (by positivity), log_zpow]; ring
  generalize ((logHornerErr N : ℚ) : ℝ) = E at *
  generalize ((dyadic (atanhFit N).err : ℚ) : ℝ) = D at *
  generalize ((logRel N : ℚ) : ℝ) = R at *
  have L₀ := abs_nonneg L
  have R₀ : 0 ≤ R := by rw [hU] at rel; linarith
  by_cases hk : k = 0
  · -- no power of 2: the last two steps change nothing
    have v : b.rnd ((k : ℝ) * (ln2Lo : ℚ) + b.rnd ((k : ℝ) * (ln2Hi : ℚ) + y)) = y := by
      rw [hk]; simp [b.rnd_eq yd]
    have ll : log x = L := by rw [ex, hk]; simp
    rw [v, ll]
    have a : |y - L| ≤ |L| * (1.152 * R) + η := by
      refine l.trans ?_
      gcongr; rw [hU] at *; linarith
    have c : |L| ≤ |y| * 1.001 + 2 * η := by
      have : |L| ≤ |y| + |y - L| := by
        calc |L| = |y - (y - L)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have : |L| * (1.152 * R) ≤ |L| * 0.0003 := by gcongr; linarith
      linarith
    have : |L| * (1.152 * R) ≤ (|y| * 1.001 + 2 * η) * (1.152 * R) := by gcongr
    have : η * R ≤ η * 1 := by gcongr; linarith
    have : 0 ≤ |y| * R := by positivity
    linarith
  · have k₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have k₀ := abs_nonneg (k : ℝ)
    -- log x is past half of k·ln 2
    have big : 0.346 * |(k : ℝ)| ≤ |log x| := by
      have : |(k : ℝ) * log 2| ≤ |log x| + |L| := by
        calc _ = |log x - L| := by rw [ex]; congr 1; ring
          _ ≤ _ := abs_sub _ _
      rw [abs_mul, abs_of_pos (by linarith : 0 < log 2)] at this
      nlinarith
    have Lx : |L| ≤ 1.003 * |log x| := by linarith
    set X := log x
    set r := b.rnd ((k : ℝ) * (ln2Hi : ℚ) + y)
    have s₁ := b.rnd_err ((k : ℝ) * (ln2Hi : ℚ) + y)
    have s₂ := b.rnd_err ((k : ℝ) * (ln2Lo : ℚ) + r)
    set v := b.rnd ((k : ℝ) * (ln2Lo : ℚ) + r)
    have kε : |(k : ℝ) * (log 2 - (ln2Hi : ℚ) - (ln2Lo : ℚ))| ≤ |X| * (2.9 * (1 / 77371252455336267181195264)) := by
      rw [abs_mul]
      have : |log 2 - (ln2Hi : ℚ) - (ln2Lo : ℚ)| ≤ 1 / 77371252455336267181195264 := by
        rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
      calc _ ≤ |(k : ℝ)| * (1 / 77371252455336267181195264) := by gcongr
        _ ≤ _ := by linarith
    have kLo : |(k : ℝ) * (ln2Lo : ℚ)| ≤ |X| * 0.00001 := by
      have hLo : ((ln2Lo : ℚ) : ℝ) = 7382048951581814 / 38685626227668133590597632 := by norm_num [ln2Lo]
      rw [abs_mul, hLo, abs_of_pos (by norm_num : (0 : ℝ) < 7382048951581814 / 38685626227668133590597632)]
      norm_num; linarith
    have yL : |y - L| ≤ |X| * (1.1545 * (E + D) + 3.08 * U) + η := by
      refine l.trans ?_
      have : |L| * (1.001 * E + 1.151 * D + 3.07 * U) ≤ 1.003 * |X| * (1.001 * E + 1.151 * D + 3.07 * U) := by
        have := U_pos; gcongr
      have X₀ := abs_nonneg X
      nlinarith [mul_nonneg X₀ E₀', mul_nonneg X₀ D₀.le, mul_nonneg X₀ U_pos.le]
    have X₀ := abs_nonneg X
    have t₁ : |(k : ℝ) * (ln2Hi : ℚ) + y| ≤ |X| * 1.001 + η := by
      have e : (k : ℝ) * (ln2Hi : ℚ) + y
          = X + (y - L) - (k * (log 2 - (ln2Hi : ℚ) - (ln2Lo : ℚ)) + k * (ln2Lo : ℚ)) := by rw [ex]; ring
      rw [e]
      have : |X| * (1.1545 * (E + D) + 3.08 * U) ≤ |X| * 0.0005 := by gcongr; rw [hU] at *; linarith
      refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
      linarith
    have t₂ : |(k : ℝ) * (ln2Lo : ℚ) + r| ≤ |X| * 1.0012 + 3 * η := by
      have : |r| ≤ |(k : ℝ) * (ln2Hi : ℚ) + y| + |r - ((k : ℝ) * (ln2Hi : ℚ) + y)| := by
        calc |r| = |((k : ℝ) * (ln2Hi : ℚ) + y) + (r - ((k : ℝ) * (ln2Hi : ℚ) + y))| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      refine (abs_add_le _ _).trans ?_
      rw [hU] at s₁; linarith
    have total : |v - X| ≤ |X| * (1.1545 * (E + D) + 5.083 * U + 2.9 * (1 / 77371252455336267181195264)) + 4 * η := by
      have e : v - X = (v - ((k : ℝ) * (ln2Lo : ℚ) + r)) + (r - ((k : ℝ) * (ln2Hi : ℚ) + y)) + (y - L)
          - k * (log 2 - (ln2Hi : ℚ) - (ln2Lo : ℚ)) := by rw [ex]; ring
      rw [e]
      refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
      have u₁ : U * |(k : ℝ) * (ln2Hi : ℚ) + y| ≤ U * (|X| * 1.001 + η) := by have := U_pos; gcongr
      have u₂ : U * |(k : ℝ) * (ln2Lo : ℚ) + r| ≤ U * (|X| * 1.0012 + 3 * η) := by have := U_pos; gcongr
      have u₃ : U * η ≤ 0.1 * η := by gcongr; rw [hU]; norm_num
      nlinarith [mul_nonneg X₀ U_pos.le]
    have tR : |v - X| ≤ |X| * (1.155 * R) + 4 * η := by
      refine total.trans ?_
      gcongr; linarith [U_pos]
    have c : |X| ≤ |v| * 1.001 + 5 * η := by
      have : |X| ≤ |v| + |v - X| := by
        calc |X| = |v - (v - X)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have : |X| * (1.155 * R) ≤ |X| * 0.0003 := by gcongr; linarith
      linarith
    have : |X| * (1.155 * R) ≤ (|v| * 1.001 + 5 * η) * (1.155 * R) := by gcongr
    have : η * R ≤ η * 0.001 := by gcongr; linarith
    have : 0 ≤ |v| * R := by positivity
    linarith

end Libq
