module

public import Libq.ExpLike
public import Libq.Exp2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# sinh, cosh and tanh

From e = e^x and its reciprocal: `exp_k::sinh`, `cosh` and `tanh` (include/q/math/detail/fp.hpp).
-/

@[expose] public section

namespace Libq
open Real

/-! ## The double tier -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `exp_k::cosh`, and the plain form of `exp_k::sinh`. -/
def coshValue (N : ℕ) (x : α) : α := let e := b.expValue N x; b.rnd (b.rnd (e + b.rnd (1 / e)) * (1 / 2))
def sinhPlain (N : ℕ) (x : α) : α := let e := b.expValue N x; b.rnd (b.rnd (e - b.rnd (1 / e)) * (1 / 2))
/-- `exp_k::tanh`. -/
def tanhValue (N : ℕ) (x : α) : α := let e := b.expValue N (b.rnd (x + x)); b.rnd (b.rnd (e - 1) / b.rnd (e + 1))

/-- The coefficients 1/(2k + 3)!, and sinh a for 0 ≤ a < ln 2 as a + a·z·P(z). -/
def sinhCoef (k : ℕ) : α := b.rnd (1 / (2 * k + 3).factorial)
def sinhSeries (NS : ℕ) (a : α) : α :=
  let z := b.rnd (a * a)
  b.rnd (b.rnd (a * z) * b.horner b.sinhCoef z NS 0 + a)
/-- The sharp form of `exp_k::sinh`. -/
def sinhSharp (N NS : ℕ) (x : α) : α :=
  let m := if |x| < (ln2Full : α) then b.sinhSeries NS |x| else b.sinhPlain N |x|
  if x < 0 then -m else m

end Machine

/-- e^x of the double tier relatively, with its reciprocal: `ε` is 1.17 times the kernel's relative error. -/
theorem expValue_rel (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 701) :
    let e := b.expValue N x
    let ε := 1.17 * ((expRel N : ℚ) : ℝ)
    0 < e ∧ |e - exp x| ≤ ε * exp x ∧ |b.rnd (1 / e) - exp (-x)| ≤ (1.001 * ε + 1.001 * U) * exp (-x)
      ∧ 1.7 * U ≤ ε ∧ ε ≤ 0.00024 ∧ 2 ^ (-1012 : ℤ) ≤ exp x ∧ 2 ^ (-1012 : ℤ) ≤ exp (-x) := by
  intro e ε
  obtain ⟨a₁, a₂, a₃⟩ := expValue_err b h₁ h₂ hx (hx'.trans (by norm_num))
  change |e - exp x| ≤ 1.16 * ((expRel N : ℚ) : ℝ) * e + 4 * η at a₁
  change 0 ≤ e at a₂
  have hη := η_pos
  have hU := U_val
  obtain ⟨-, f₁, f₂⟩ := expRel_facts h₁ h₂
  have f₁ := (Rat.cast_le (K := ℝ)).2 f₁
  have f₂ := (Rat.cast_le (K := ℝ)).2 f₂
  push_cast at f₁ f₂
  rw [u_cast] at f₁
  set R := ((expRel N : ℚ) : ℝ)
  -- the result stays above the subnormal range by far more than its error
  have range : ∀ t : ℝ, -701 ≤ t → (2 : ℝ) ^ (-1012 : ℤ) ≤ exp t := fun t ht => by
    rw [← exp_int_mul_log_two]
    refine exp_le_exp.2 (le_trans ?_ ht)
    have := log_two_gt_d9; push_cast; linarith
  obtain ⟨x₁, x₂⟩ := abs_le.1 hx'
  have E₁ := range x x₁
  have E₂ := range (-x) (by linarith)
  have small : 4 * η ≤ 0.004 * (U * 2 ^ (-1012 : ℤ)) := by
    have e₁ : 4 * η = 2 ^ (-1073 : ℤ) := by unfold η; rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have e₂ : U * 2 ^ (-1012 : ℤ) = 2 ^ (-1065 : ℤ) := by unfold U; rw [← zpow_add₀ (by norm_num)]; norm_num
    have e₃ : (2 : ℝ) ^ (-1073 : ℤ) = 1 / 256 * 2 ^ (-1065 : ℤ) := by
      rw [show (1 / 256 : ℝ) = 2 ^ (-8 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e₁, e₂, e₃]; gcongr; norm_num
  have E₀ := exp_pos x
  have U₀ := U_pos
  have UE : U * 2 ^ (-1012 : ℤ) ≤ U * exp x := by gcongr
  have RE : 3 / 2 * U * exp x ≤ R * exp x := by gcongr
  have R₀ : 0 ≤ R := by linarith
  have top : e ≤ 1.0004 * exp x := by
    have := (abs_le.1 a₁).2
    have : 1.16 * R * e ≤ 1.16 * (1 / 5000) * e := by gcongr
    have : U * exp x ≤ 1e-9 * exp x := by gcongr; rw [hU]; norm_num
    linarith
  have close : |e - exp x| ≤ ε * exp x := by
    have : 1.16 * R * e ≤ 1.16 * R * (1.0004 * exp x) := by gcongr
    change _ ≤ 1.17 * R * exp x
    refine a₁.trans ?_
    linarith
  have ε₁ : 1.7 * U ≤ ε := by change 1.7 * U ≤ 1.17 * R; linarith
  have ε₂ : ε ≤ 0.00024 := by change 1.17 * R ≤ _; linarith
  have e₀ : 0.9997 * exp x ≤ e := by
    have := (abs_le.1 close).1
    have : ε * exp x ≤ 0.00024 * exp x := by gcongr
    linarith
  have ep : 0 < e := by linarith
  -- the reciprocal
  have inv : |1 / e - exp (-x)| ≤ 1.0004 * ε * exp (-x) := by
    have s : 1 / e - exp (-x) = -(e - exp x) / e * exp (-x) := by rw [exp_neg]; field_simp; ring
    rw [s, abs_mul, abs_div, abs_neg, abs_of_pos ep, abs_of_pos (exp_pos _)]
    gcongr
    rw [div_le_iff₀ ep]
    calc _ ≤ ε * exp x := close
      _ ≤ 1.0004 * ε * (0.9997 * exp x) := by
        have : 0 ≤ ε * exp x := by positivity
        linarith
      _ ≤ _ := by gcongr
  have E₃ := exp_pos (-x)
  have i₁ := abs_sub_abs_le_abs_sub (1 / e) (exp (-x))
  have i₀ : 0 < 1 / e := by positivity
  rw [abs_of_pos i₀, abs_of_pos E₃] at i₁
  have i₂ : 1 / e ≤ 1.0003 * exp (-x) := by
    have : 1.0004 * ε * exp (-x) ≤ 1.0004 * 0.00024 * exp (-x) := by gcongr
    linarith
  have i₃ : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 / e| := by
    have low := (abs_le.1 inv).1
    have : 1.0004 * ε * exp (-x) ≤ 1.0004 * 0.00024 * exp (-x) := by gcongr
    rw [abs_of_pos i₀]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * 2 ^ (-1012 : ℤ) := by
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have r := b.rnd_err_normal i₃
  rw [abs_of_pos i₀] at r
  refine ⟨ep, close, ?_, ε₁, ε₂, E₁, E₂⟩
  calc |b.rnd (1 / e) - exp (-x)| = |(b.rnd (1 / e) - 1 / e) + (1 / e - exp (-x))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ U * (1.0003 * exp (-x)) + 1.0004 * ε * exp (-x) := add_le_add (r.trans (by gcongr)) inv
    _ ≤ _ := by
      have : 0 ≤ ε * exp (-x) := mul_nonneg (by linarith) E₃.le
      have : 0 ≤ U * exp (-x) := by positivity
      linarith

/-- **cosh in double**, relatively: e^x's error and two roundings. -/
theorem coshValue_err (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 701) :
    |b.coshValue N x - cosh x| ≤ 1.002 * (1.17 * ((expRel N : ℚ) : ℝ) + 2 * U) * cosh x + η
      ∧ |b.sinhPlain N x - sinh x| ≤ 1.002 * ((1.17 * ((expRel N : ℚ) : ℝ) + U) * cosh x + U * |sinh x|) + η := by
  obtain ⟨ep, a₁, a₂, ε₁, ε₂, E₁, E₂⟩ := expValue_rel b h₁ h₂ hx hx'
  unfold Machine.coshValue Machine.sinhPlain
  dsimp only
  set e := b.expValue N x
  set i := b.rnd (1 / e)
  set ε := 1.17 * ((expRel N : ℚ) : ℝ)
  have hU := U_val
  have U₀ := U_pos
  have P := exp_pos x
  have Q := exp_pos (-x)
  have ed : IsDouble e := b.rnd_double _
  have C : cosh x = (exp x + exp (-x)) / 2 := cosh_eq x
  have S : sinh x = (exp x - exp (-x)) / 2 := sinh_eq x
  have Cp := cosh_pos x
  have half : ∀ t : ℝ, |b.rnd (b.rnd t * (1 / 2)) - b.rnd t * (1 / 2)| ≤ η := fun t => by
    have := b.rnd_mul_zpow (b.rnd_double t) (-1)
    rwa [zpow_neg_one, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at this
  have s₁ := (b.sum_err ed (b.rnd_double (1 / e))).1
  have s₂ := (b.sum_err ed (b.rnd_double (1 / e)).neg).1
  rw [← sub_eq_add_neg] at s₂
  change |b.rnd (e + i) - (e + i)| ≤ U * |e + i| at s₁
  change |b.rnd (e - i) - (e - i)| ≤ U * |e - i| at s₂
  have both : |e - exp x| + |i - exp (-x)| ≤ (2.002 * ε + 2.002 * U) * cosh x := by
    have : ε * exp x ≤ (1.001 * ε + 1.001 * U) * exp x := by gcongr; linarith
    rw [C]; linarith
  have UC : 0 ≤ U * cosh x := by positivity
  have εC : 0 ≤ ε * cosh x := mul_nonneg (by linarith) Cp.le
  have εU : U * ((2.002 * ε + 2.002 * U) * cosh x) ≤ 0.0005 * (U * cosh x) := by
    have : 2.002 * ε + 2.002 * U ≤ 0.0005 := by rw [hU]; linarith
    calc _ ≤ U * (0.0005 * cosh x) := by gcongr
      _ = _ := by ring
  constructor
  · have h := half (e + i)
    have m : |e + i| ≤ 2 * cosh x + (|e - exp x| + |i - exp (-x)|) := by
      calc |e + i| = |2 * cosh x + ((e - exp x) + (i - exp (-x)))| := by rw [C]; congr 1; ring
        _ ≤ |2 * cosh x| + |(e - exp x) + (i - exp (-x))| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_pos (by positivity : 0 < 2 * cosh x)]; gcongr; exact abs_add_le _ _
    have Um : U * |e + i| ≤ U * (2 * cosh x + (2.002 * ε + 2.002 * U) * cosh x) := by gcongr; linarith
    have split : b.rnd (b.rnd (e + i) * (1 / 2)) - cosh x = (b.rnd (b.rnd (e + i) * (1 / 2)) - b.rnd (e + i) * (1 / 2))
        + 1 / 2 * ((b.rnd (e + i) - (e + i)) + (e - exp x) + (i - exp (-x))) := by rw [C]; ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := (abs_add_le ((b.rnd (e + i) - (e + i)) + (e - exp x)) (i - exp (-x))).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  · have h := half (e - i)
    have m : |e - i| ≤ 2 * |sinh x| + (|e - exp x| + |i - exp (-x)|) := by
      calc |e - i| = |2 * sinh x + ((e - exp x) - (i - exp (-x)))| := by rw [S]; congr 1; ring
        _ ≤ |2 * sinh x| + |(e - exp x) - (i - exp (-x))| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul, abs_two]; gcongr; exact abs_sub _ _
    have Um : U * |e - i| ≤ U * (2 * |sinh x| + (2.002 * ε + 2.002 * U) * cosh x) := by gcongr; linarith
    have US : 0 ≤ U * |sinh x| := by positivity
    have split : b.rnd (b.rnd (e - i) * (1 / 2)) - sinh x = (b.rnd (b.rnd (e - i) * (1 / 2)) - b.rnd (e - i) * (1 / 2))
        + 1 / 2 * ((b.rnd (e - i) - (e - i)) + (e - exp x) - (i - exp (-x))) := by rw [S]; ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := (abs_sub ((b.rnd (e - i) - (e - i)) + (e - exp x)) (i - exp (-x))).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith

/-- **tanh in double**: e^2x's error moves it by at most half of that, absolutely; the two sums and the quotient round. -/
theorem tanhValue_err (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 350) :
    |b.tanhValue N x - tanh x| ≤ 0.501 * (1.17 * ((expRel N : ℚ) : ℝ)) + 3.01 * U * |b.tanhValue N x| + 2 * η
      ∧ |b.tanhValue N x| ≤ 1.001 := by
  have dd : IsDouble (x + x) := by
    have := hx.mul_zpow (k := 1) (by norm_num)
    rw [zpow_one] at this; convert this using 1; ring
  obtain ⟨ep, a₁, -, ε₁, ε₂, -, -⟩ := expValue_rel b h₁ h₂ dd (by rw [← two_mul, abs_mul, abs_two]; linarith)
  unfold Machine.tanhValue
  dsimp only
  rw [b.rnd_eq dd]
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  set e := b.expValue N (x + x)
  set ε := 1.17 * ((expRel N : ℚ) : ℝ)
  set E := exp (x + x) with hE
  have E₀ : 0 < E := exp_pos _
  have ed : IsDouble e := b.rnd_double _
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  have T : tanh x = (E - 1) / (E + 1) := by
    have p := exp_pos x
    have q : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, hE, exp_add, div_div_div_cancel_right₀ (by norm_num), div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * exp x) * q
  -- the two sums and the quotient
  have n₁ := (b.sum_err ed one.neg).1
  have d₁ := (b.sum_err ed one).1
  rw [← sub_eq_add_neg] at n₁
  set n := b.rnd (e - 1)
  set d := b.rnd (e + 1)
  have e1 : 0 < e + 1 := by linarith
  rw [abs_of_pos e1] at d₁
  obtain ⟨d₂, d₃⟩ := abs_le.1 d₁
  have dp : 0.999999 * (e + 1) ≤ d := by rw [hU] at d₂; linarith
  have d0 : 0 < d := by linarith
  set w := (e - 1) / (e + 1) with hw
  have wn : |e - 1| = |w| * (e + 1) := by rw [hw, abs_div, abs_of_pos e1]; field_simp
  have w₁ : |w| ≤ 1 := by
    rw [hw, abs_div, abs_of_pos e1, div_le_one e1, abs_le]; constructor <;> linarith
  have W := abs_nonneg w
  have q₁ : |n / d - w| ≤ 2.001 * U * |w| := by
    have s : n / d - w = ((n - (e - 1)) - w * (d - (e + 1))) / d := by rw [hw]; field_simp; ring
    rw [s, abs_div, abs_of_pos d0, div_le_iff₀ d0]
    have m := abs_mul_le (le_refl |w|) d₁
    rw [wn] at n₁
    have Uw : 0 ≤ U * |w| := by have := U_pos; positivity
    calc _ ≤ |n - (e - 1)| + |w * (d - (e + 1))| := abs_sub _ _
      _ ≤ 2 * (U * |w|) * (e + 1) := by linarith
      _ ≤ 2.001 * U * |w| * (0.999999 * (e + 1)) := by
        have : 0 ≤ U * |w| * (e + 1) := by positivity
        linarith
      _ ≤ _ := by gcongr
  have r := b.rnd_err (n / d)
  set v := b.rnd (n / d)
  have q₂ := abs_sub_abs_le_abs_sub (n / d) w
  have v₁ := abs_sub_abs_le_abs_sub v (n / d)
  have v₂ : |v - w| ≤ 3.002 * U * |w| + η := by
    calc |v - w| = |(v - n / d) + (n / d - w)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  have v₃ := abs_sub_abs_le_abs_sub w v
  rw [abs_sub_comm] at v₃
  -- e's error
  have m : |w - tanh x| ≤ 0.501 * ε := by
    have E1 : 0 < E + 1 := by linarith
    have s : w - tanh x = 2 * (e - E) / ((e + 1) * (E + 1)) := by rw [hw, T]; field_simp; ring
    rw [s, abs_div, abs_mul, abs_two, abs_of_pos (by positivity : 0 < (e + 1) * (E + 1)), div_le_iff₀ (by positivity)]
    have low : 0.9997 * (E + 1) ≤ e + 1 := by
      have := (abs_le.1 a₁).1
      have : ε * E ≤ 0.00024 * E := by gcongr
      linarith
    have sq : 4 * E ≤ (E + 1) * (E + 1) := by nlinarith [sq_nonneg (E - 1)]
    have ε₀ : 0 ≤ ε := by have := U_pos; linarith
    calc 2 * |e - E| ≤ 2 * (ε * E) := by gcongr
      _ = 0.5 * ε * (4 * E) := by ring
      _ ≤ 0.5 * ε * ((E + 1) * (E + 1)) := by gcongr
      _ ≤ 0.501 * ε * (0.9997 * (E + 1) * (E + 1)) := by
        have : 0 ≤ ε * ((E + 1) * (E + 1)) := by positivity
        linarith
      _ ≤ _ := by gcongr
  constructor
  · calc |v - tanh x| = |(v - w) + (w - tanh x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  · rw [hU] at *; linarith

/-! ### The sharp sinh -/

def sinhA (k : ℕ) : ℚ := 1 / (2 * k + 3).factorial
/-- `z_sinh`. -/
def zSinh : ℚ := 4805 / 10000
def sinhHorner (NS : ℕ) : ℚ × ℚ := hornerBound sinhA (fun k => coefErr (2 * k + 3).factorial) zSinh (10001 / 10000 * u) NS 0
/-- `sinh_poly_rel`, before `up`. -/
def sinhPolyRel (NS : ℕ) : ℚ :=
  zSinh * (2 * u * (sinhHorner NS).1 + (sinhHorner NS).2) + zSinh ^ (NS + 1) / (2 * NS + 3).factorial * (101 / 100) + u

/-- The targets that take the sharp form have 6 to 9 terms. -/
theorem sinhHorner_facts {NS : ℕ} (h₁ : 6 ≤ NS) (h₂ : NS ≤ 9) : 0 ≤ (sinhHorner NS).2 ∧ (sinhHorner NS).2 ≤ 1 / 10 ^ 15
    ∧ 0 ≤ (sinhHorner NS).1 ∧ (sinhHorner NS).1 ≤ 18 / 100 ∧ zSinh ^ (NS + 1) / (2 * NS + 3).factorial ≤ 1 / 10 ^ 14 := by
  interval_cases NS <;> decide +kernel

theorem sinhPolyRel_le {NS : ℕ} (h₁ : 6 ≤ NS) (h₂ : NS ≤ 9) : sinhPolyRel NS ≤ 1 / 10 ^ 12 := by
  interval_cases NS <;> decide +kernel

theorem sinhSeries_err (b : Build) {NS : ℕ} (h₁ : 6 ≤ NS) (h₂ : NS ≤ 9) {a : ℝ} (a₀ : 0 ≤ a) (a₁ : a ≤ 0.69315) :
    |b.sinhSeries NS a - sinh a| ≤ 1.1 * ((sinhPolyRel NS : ℚ) : ℝ) * sinh a + 3 * η := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have U₀ := U_pos
  have zv : ((zSinh : ℚ) : ℝ) = 0.4805 := by norm_num [zSinh]
  have aa : |a * a| ≤ 0.48046 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have z₁ := b.rnd_err (a * a)
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := sinhHorner_facts h₁ h₂
  have c := fun {x y : ℚ} (h : x ≤ y) => (Rat.cast_le (K := ℝ)).2 h
  have f₁ := c f₁; have f₂ := c f₂; have f₃ := c f₃; have f₄ := c f₄; have f₅ := c f₅
  push_cast at f₁ f₂ f₃ f₄ f₅
  rw [zv] at f₅
  obtain ⟨g₁, g₂⟩ := horner_err b (c := b.sinhCoef) (a := sinhA) (e := fun k => coefErr (2 * k + 3).factorial) (Z := zSinh)
    (Dz := 10001 / 10000 * u) (by unfold zSinh; norm_num) (by unfold u; norm_num) (fun k => coefErr_nonneg _)
    (z := a * a) (z' := b.rnd (a * a)) (by rw [zv]; linarith)
    (z₁.trans (by rw [zv]; push_cast; rw [u_cast]; rw [hU] at *; linarith)) NS 0 (fun i hi => by
      have h := coef_err b 0 (Nat.factorial_pos (2 * i + 3)) (lt_of_le_of_lt (Nat.factorial_le (by omega : 2 * i + 3 ≤ 20)) (by decide +kernel))
      rw [pow_zero] at h
      rw [zero_add]; unfold sinhA Machine.sinhCoef; push_cast at h ⊢; exact h)
  change _ ≤ (((sinhHorner NS).1 : ℚ) : ℝ) at g₁
  change _ ≤ (((sinhHorner NS).2 : ℚ) : ℝ) at g₂
  unfold Machine.sinhSeries
  dsimp only
  set z := b.rnd (a * a)
  set g := b.horner b.sinhCoef z NS 0
  set G := polyFrom (fun k => ((sinhA k : ℚ) : ℝ)) (a * a) NS 0 with hG
  have rel : ((sinhPolyRel NS : ℚ) : ℝ) = 0.4805 * (2 * U * ((sinhHorner NS).1 : ℚ) + ((sinhHorner NS).2 : ℚ))
      + 0.4805 ^ (NS + 1) / (2 * NS + 3).factorial * (101 / 100) + U := by
    rw [sinhPolyRel]; push_cast; rw [u_cast, zv]
  rw [rel]
  generalize (((sinhHorner NS).1 : ℚ) : ℝ) = P at *
  generalize (((sinhHorner NS).2 : ℚ) : ℝ) = H at *
  -- the series and what it leaves out
  have trunc : |sinh a - (a + a * (a * a) * G)| ≤ 1.1 * (0.4805 ^ (NS + 1) / (2 * NS + 3).factorial) * a := by
    have b₁ := exp_bound (x := a) (by rw [abs_of_nonneg a₀]; linarith) (n := 2 * NS + 3) (by omega)
    have b₂ := exp_bound (x := -a) (by rw [abs_neg, abs_of_nonneg a₀]; linarith) (n := 2 * NS + 3) (by omega)
    rw [abs_neg] at b₂
    have S : a + a * (a * a) * G = (∑ m ∈ Finset.range (2 * NS + 3), a ^ m / m.factorial
        - ∑ m ∈ Finset.range (2 * NS + 3), (-a) ^ m / m.factorial) / 2 := by
      rw [hG, polyFrom_eq]
      clear * - h₁ h₂
      interval_cases NS <;> norm_num [Finset.sum_range_succ, Nat.factorial, sinhA] <;> ring
    have t : |a| ^ (2 * NS + 3) * (((2 * NS + 3).succ : ℕ) / ((2 * NS + 3).factorial * ((2 * NS + 3 : ℕ) : ℝ)))
        ≤ 1.1 * (0.4805 ^ (NS + 1) / (2 * NS + 3).factorial) * a := by
      rw [abs_of_nonneg a₀, show 2 * NS + 3 = 2 * (NS + 1) + 1 by ring, pow_succ a, pow_mul]
      have sq : a ^ 2 ≤ 0.4805 := by nlinarith
      have ratio : (((2 * (NS + 1) + 1).succ : ℕ) : ℝ) / ((2 * (NS + 1) + 1 : ℕ) : ℝ) ≤ 1.1 := by
        rw [div_le_iff₀ (by positivity)]
        have : (6 : ℝ) ≤ NS := by exact_mod_cast h₁
        push_cast; linarith
      calc _ = (a ^ 2) ^ (NS + 1) / (2 * (NS + 1) + 1).factorial * a
            * ((((2 * (NS + 1) + 1).succ : ℕ) : ℝ) / ((2 * (NS + 1) + 1 : ℕ) : ℝ)) := by field_simp
        _ ≤ 0.4805 ^ (NS + 1) / (2 * (NS + 1) + 1).factorial * a * 1.1 := by gcongr
        _ = _ := by ring
    rw [S, sinh_eq]
    have e : (exp a - exp (-a)) / 2 - (∑ m ∈ Finset.range (2 * NS + 3), a ^ m / m.factorial
        - ∑ m ∈ Finset.range (2 * NS + 3), (-a) ^ m / m.factorial) / 2
        = 1 / 2 * ((exp a - ∑ m ∈ Finset.range (2 * NS + 3), a ^ m / m.factorial)
          - (exp (-a) - ∑ m ∈ Finset.range (2 * NS + 3), (-a) ^ m / m.factorial)) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_sub (exp a - ∑ m ∈ Finset.range (2 * NS + 3), a ^ m / m.factorial)
      (exp (-a) - ∑ m ∈ Finset.range (2 * NS + 3), (-a) ^ m / m.factorial)
    linarith
  set τ : ℝ := 0.4805 ^ (NS + 1) / (2 * NS + 3).factorial
  have aS : a ≤ sinh a := self_le_sinh_iff.2 a₀
  have az : |a| = a := abs_of_nonneg a₀
  have z₂ : |z| ≤ 0.48047 := by have := abs_sub_abs_le_abs_sub z (a * a); rw [hU] at z₁ hη'; linarith
  have g₃ : |g| ≤ P + H := by have := abs_sub_abs_le_abs_sub g G; linarith
  have g₄ : |g| ≤ 0.1801 := g₃.trans (by norm_num at f₂ f₄; linarith)
  have r₁ := b.rnd_err (a * z)
  have m₀ := abs_mul_le (by rw [az] : |a| ≤ a) z₂
  set k := b.rnd (a * z)
  have k₁ : |k - a * z| ≤ 0.48048 * U * a + η := by rw [hU] at *; linarith
  have m₁ := abs_mul_le k₁ g₄
  have m₂ := abs_mul_le (abs_mul_le (by rw [az] : |a| ≤ a) (z₁.trans (by rw [hU] at *; linarith : _ ≤ 0.48047 * U))) g₃
  have m₃ := abs_mul_le (abs_mul_le (by rw [az] : |a| ≤ a) aa) g₂
  have m₄ := abs_mul_le k₁ g₃
  have q : |k * g - a * (a * a) * G| ≤ a * (0.4805 * (2.002 * U * (P + H) + H)) + η := by
    have e : k * g - a * (a * a) * G = (k - a * z) * g + a * (z - a * a) * g + a * (a * a) * (g - G) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have : 0 ≤ U * a * (P + H) := by positivity
    have : 0 ≤ a * H := by positivity
    have : η * (P + H) ≤ η * 1 := by gcongr; norm_num at f₂ f₄; linarith
    linarith
  have r₂ := b.rnd_err (k * g + a)
  set v := b.rnd (k * g + a)
  have S₀ : 0 ≤ sinh a := a₀.trans aS
  have τ₀ : 0 ≤ τ := by positivity
  have τ₁ : τ ≤ 1 / 10 ^ 14 := f₅
  -- before the last rounding
  have near : |k * g + a - sinh a| ≤ a * (0.4805 * (2.002 * U * (P + H) + H) + 1.1 * τ) + η := by
    have e : k * g + a - sinh a = (k * g - a * (a * a) * G) - (sinh a - (a + a * (a * a) * G)) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith
  set ρ := 0.4805 * (2.002 * U * (P + H) + H) + 1.1 * τ with hρ
  have UH : U * H ≤ 0.001 * H := by gcongr; rw [hU]; norm_num
  have UP : 0 ≤ U * P := by positivity
  have ρ₀ : 0 ≤ ρ := by positivity
  have ρ₁ : ρ ≤ 0.001 := by
    have up : U * P ≤ 1e-15 := by
      calc U * P ≤ U * 1 := by gcongr; norm_num at f₄; linarith
        _ ≤ _ := by rw [hU]; norm_num
    have h₃ : H ≤ 1e-15 := f₂.trans (by norm_num)
    have t₃ : τ ≤ 1e-14 := τ₁.trans (by norm_num)
    rw [hρ]; linarith
  have aρ : a * ρ ≤ sinh a * ρ := by gcongr
  have size : |k * g + a| ≤ 1.001 * sinh a + η := by
    have := abs_sub_abs_le_abs_sub (k * g + a) (sinh a)
    rw [abs_of_nonneg S₀] at this
    have : sinh a * ρ ≤ sinh a * 0.001 := by gcongr
    linarith
  have Us : U * |k * g + a| ≤ U * (1.001 * sinh a + η) := by gcongr
  have Uη : U * η ≤ 0.001 * η := by gcongr; rw [hU]; norm_num
  calc |v - sinh a| = |(v - (k * g + a)) + (k * g + a - sinh a)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ sinh a * (ρ + 1.001 * U) + 3 * η := by linarith
    _ ≤ sinh a * (1.1 * (0.4805 * (2 * U * P + H) + τ * (101 / 100) + U)) + 3 * η := by
      gcongr
      rw [hρ]; linarith
    _ = _ := by ring

/-- The plain form from ln 2 on, relatively: cosh is at most 5/3 of sinh there. (`ln2_full` lies 2.3·10^-17 below ln 2.) -/
theorem sinhPlain_far (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {a : ℝ} (ha : IsDouble a) (a₁ : ((ln2Full : ℚ) : ℝ) ≤ a)
    (a₂ : a ≤ 701) : |b.sinhPlain N a - sinh a| ≤ (1.17 * ((expRel N : ℚ) : ℝ) * 1.6684 + 1.3344 * U) * sinh a + η := by
  have c : ((ln2Full : ℚ) : ℝ) = 6243314768165359 / 9007199254740992 := by norm_num [ln2Full]
  rw [c] at a₁
  have l := log_two_lt_d9
  have a₀ : 0 < a := lt_of_lt_of_le (by norm_num) a₁
  obtain ⟨ep, e₁, e₂, ε₁, ε₂, -, -⟩ := expValue_rel b h₁ h₂ ha (by rw [abs_of_pos a₀]; exact a₂)
  unfold Machine.sinhPlain
  dsimp only
  set e := b.expValue N a
  set i := b.rnd (1 / e)
  set ε := 1.17 * ((expRel N : ℚ) : ℝ)
  have hU := U_val
  have U₀ := U_pos
  -- E = e^a is 2 at least, but for a hair
  set E := exp a with hE
  have E₂ : 1.99999999 ≤ E := by
    have : log 2 - 1e-9 ≤ a := by linarith
    have h := exp_le_exp.2 this
    rw [exp_sub, exp_log (by norm_num)] at h
    have k : exp 1e-9 ≤ 1.000000002 := by
      have := abs_exp_sub_one_le (d := 1e-9) (by rw [abs_of_pos (by norm_num)]; norm_num)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1e-9)] at this
      linarith [(abs_le.1 this).2]
    refine le_trans ?_ h
    rw [le_div_iff₀ (exp_pos _)]; linarith
  have I₀ := exp_pos (-a)
  have EI : E * exp (-a) = 1 := by rw [hE, ← exp_add]; simp
  set I := exp (-a)
  have S : sinh a = (E - I) / 2 := sinh_eq a
  have IE : I ≤ 0.250000003 * E := by nlinarith
  have s₂ := (b.sum_err (b.rnd_double _ : IsDouble e) (b.rnd_double (1 / e)).neg).1
  rw [← sub_eq_add_neg] at s₂
  change |b.rnd (e - i) - (e - i)| ≤ U * |e - i| at s₂
  have h : |b.rnd (b.rnd (e - i) * (1 / 2)) - b.rnd (e - i) * (1 / 2)| ≤ η := by
    have := b.rnd_mul_zpow (b.rnd_double (e - i)) (-1)
    rwa [zpow_neg_one, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at this
  have ε₀ : 0 ≤ ε := by linarith
  have εE : 0 ≤ ε * E := by positivity
  have UE : 0 ≤ U * E := by positivity
  have εI : ε * I ≤ ε * (0.250000003 * E) := by gcongr
  have UI : U * I ≤ U * (0.250000003 * E) := by gcongr
  have m : |e - i| ≤ 1.001 * E := by
    have m₁ := abs_sub_abs_le_abs_sub (e - i) (E - I)
    have : |(e - i) - (E - I)| ≤ |e - E| + |i - I| := by
      calc _ = |(e - E) - (i - I)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have : |E - I| ≤ E := by rw [abs_of_nonneg (by linarith)]; linarith
    have : ε * E ≤ 0.00024 * E := by gcongr
    have : U * E ≤ 1e-9 * E := by gcongr; rw [hU]; norm_num
    linarith
  have m' : |e - i| ≤ (E - I) + (ε * E + (1.001 * ε + 1.001 * U) * I) := by
    have m₁ := abs_sub_abs_le_abs_sub (e - i) (E - I)
    have : |(e - i) - (E - I)| ≤ |e - E| + |i - I| := by
      calc _ = |(e - E) - (i - I)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_of_nonneg (by linarith : 0 ≤ E - I)] at m₁
    linarith
  have Um : U * |e - i| ≤ U * ((E - I) + 0.0005 * E) := by
    gcongr
    refine m'.trans ?_
    have : ε * E ≤ 0.00024 * E := by gcongr
    have : U * E ≤ 1e-9 * E := by gcongr; rw [hU]; norm_num
    linarith
  have split : b.rnd (b.rnd (e - i) * (1 / 2)) - sinh a = (b.rnd (b.rnd (e - i) * (1 / 2)) - b.rnd (e - i) * (1 / 2))
      + 1 / 2 * ((b.rnd (e - i) - (e - i)) + (e - E) - (i - I)) := by rw [S]; ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := (abs_sub ((b.rnd (e - i) - (e - i)) + (e - E)) (i - I)).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [S]
  linarith

/-- **The sharp sinh in double**, relatively. -/
theorem sinhSharp_err (b : Build) {N NS : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) (h₃ : 6 ≤ NS) (h₄ : NS ≤ 9) {x : ℝ} (hx : IsDouble x)
    (hx' : |x| ≤ 701) : |b.sinhSharp N NS x - sinh x|
      ≤ max (1.1 * ((sinhPolyRel NS : ℚ) : ℝ)) (1.17 * ((expRel N : ℚ) : ℝ) * 1.6684 + 1.3344 * U) * |sinh x| + 3 * η := by
  have hη := η_pos
  set K := max (1.1 * ((sinhPolyRel NS : ℚ) : ℝ)) (1.17 * ((expRel N : ℚ) : ℝ) * 1.6684 + 1.3344 * U)
  have c : ((ln2Full : ℚ) : ℝ) ≤ 0.69315 := by norm_num [ln2Full]
  have S₀ : 0 ≤ sinh |x| := sinh_nonneg_iff.2 (abs_nonneg x)
  have main : |(if |x| < ((ln2Full : ℚ) : ℝ) then b.sinhSeries NS |x| else b.sinhPlain N |x|) - sinh (|x|)| ≤ K * sinh |x| + 3 * η := by
    split_ifs with h
    · refine (sinhSeries_err b h₃ h₄ (abs_nonneg x) (h.le.trans c)).trans ?_
      gcongr; exact le_max_left _ _
    · refine (sinhPlain_far b h₁ h₂ hx.abs (not_lt.1 h) hx').trans ?_
      have : (1.17 * ((expRel N : ℚ) : ℝ) * 1.6684 + 1.3344 * U) * sinh |x| ≤ K * sinh |x| := by gcongr; exact le_max_right _ _
      linarith
  have sa : |sinh x| = sinh |x| := abs_sinh x
  unfold Machine.sinhSharp
  dsimp only
  rw [sa]
  set m := if |x| < ((ln2Full : ℚ) : ℝ) then b.sinhSeries NS |x| else b.sinhPlain N |x|
  split_ifs with h
  · rw [abs_of_neg h, sinh_neg] at main
    rw [abs_of_neg h, sinh_neg]
    rw [← abs_neg]; convert main using 2; ring
  · rw [abs_of_nonneg (not_lt.1 h)] at main ⊢
    exact main

end Libq
