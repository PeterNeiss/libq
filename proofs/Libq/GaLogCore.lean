module

public import Libq.GaRootCore
public import Libq.AtanDouble
public import Libq.InvHypCore

/-!
# log of a multivector on the integer path

`ga_log_core` (include/q/units/detail/geoalg_log.hpp) at any precision. For `x = s + y` with `y² = -z` a number,
`log x = ½ log(s² + z) + y h`, where `h` is the angle of `s + i√z` over `√z`, or `log((s + λ)/(s - λ))/(2λ)` with
`λ = √(-z)`. Each part of the result is within the error that the core states. The bounds of the quotients are
`double`s in the code, with a factor `1 + 2^-40` that the definitions leave out: it is there for their roundings.
-/

@[expose] public section

namespace Libq
open Real

noncomputable def gaAngle (s z : ℝ) : ℝ :=
  if 0 < z then atan2R √z s / √z else log ((s + √(-z)) / (s - √(-z))) / (2 * √(-z))

/-! ## The code -/

/-- `quotient_error`: of `t = x/y` at scale `2^T`, `x` known within `ex` and `y` within `ey` units. -/
def quotError (T : ℕ) (y : ℤ) (ex ey : ℚ) (t : ℤ) : ℚ := (ex + |(t : ℚ)| / 2 ^ T * ey) / (y / 2 ^ T - ey / 2 ^ T) + 2

/-- `θ = atan2(√z, s)` and its error. -/
def gaTheta (T : ℕ) (s z : ℚ) : ℤ × ℚ :=
  let r := sqrtQ z T
  let sq := nearDiv (s.num * 2 ^ T) s.den
  let as := |sq|
  if r ≤ as then
    let t := truncDiv (r * 2 ^ T) as.toNat
    (if sq < 0 then piQ T - atanFixed T t else atanFixed T t, 9 + 1 + quotError T as 1 1 t)
  else
    let t := truncDiv (sq * 2 ^ T) r.toNat
    (piQ (T - 1) - atanFixed T t, 9 + 1 + quotError T r 1 1 t)
/-- `h` at scale `2^T` for `z > 0`, and its error. -/
def gaAngleQ (T : ℕ) (s z : ℚ) : ℤ × ℚ :=
  let r := sqrtQ z T
  let th := gaTheta T s z
  let f := truncDiv (th.1 * 2 ^ T) r.toNat
  (f, quotError T r th.2 1 f)

/-- `h` at scale `2^(T+1)` for `z < 0`, and its error, where `s - λ` is clear of 0. -/
def gaRapidity (T : ℕ) (s z : ℚ) : ℤ × ℚ :=
  let l := sqrtQ (-z) T
  let sq := nearDiv (s.num * 2 ^ T) s.den
  let a := truncDiv ((sq + l) * 2 ^ T) (sq - l).toNat
  let lg := logFixed T a.toNat 0
  let ea := quotError T (sq - l) 2 2 a
  let f := truncDiv (lg.1 * 2 ^ T) l.toNat
  (f, quotError T l (lg.2 + ea / (a / 2 ^ T - ea / 2 ^ T)) 1 f)

/-- `times_part`: a factor times the coefficient `y`, and the bound. -/
def timesPart (f : ℤ × ℚ) (y : ℚ) : ℤ × ℚ := (nearDiv (f.1 * y.num) y.den, f.2 * |y| + 2)

/-! ## Quotients -/

/-- What a quotient's error is before its last rounding. -/
theorem quot_near {P x y X Y ex ey : ℝ} (hP : 0 < P) (hx : |x - X * P| ≤ ex) (hy : |y - Y * P| ≤ ey) (y₀ : ey < y) :
    |x * P / y - X / Y * P| ≤ (|x / y| * ey + ex) * P / (y - ey) := by
  have e₀ : 0 ≤ ey := (abs_nonneg _).trans hy
  have y₁ : 0 < y := by linarith
  have YP : y - ey ≤ Y * P := by linarith [(abs_le.1 hy).2]
  have YP₀ : 0 < Y * P := by linarith
  have Y₀ : Y ≠ 0 := by rintro rfl; simp at YP₀
  have e : x * P / y - X / Y * P = (-(x / y) * (y - Y * P) + (x - X * P)) * P / (Y * P) := by field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hP, abs_of_pos YP₀]
  have n : |-(x / y) * (y - Y * P) + (x - X * P)| ≤ |x / y| * ey + ex := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg]; gcongr
  have d : 0 < y - ey := by linarith
  have : 0 ≤ |x / y| * ey + ex := (abs_nonneg _).trans n
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right n hP.le) d YP

/-- **`quotient_error` holds** for a divisor of at least three times its error. -/
theorem quotError_err {T : ℕ} {x y : ℤ} {X Y : ℝ} {ex ey : ℚ} (hx : |(x : ℝ) - X * 2 ^ T| ≤ ex)
    (hy : |(y : ℝ) - Y * 2 ^ T| ≤ ey) (y₀ : 0 < y) (y₁ : 3 * ey ≤ y) :
    let t := truncDiv (x * 2 ^ T) y.toNat
    |(t : ℝ) - X / Y * 2 ^ T| ≤ quotError T y ex ey t - 0.5 := by
  intro t
  have P₀ : (0 : ℝ) < 2 ^ T := by positivity
  have y₀' : (0 : ℝ) < y := by exact_mod_cast y₀
  have y₁' : 3 * (ey : ℝ) ≤ y := by exact_mod_cast y₁
  have e₀ : (0 : ℝ) ≤ ey := (abs_nonneg _).trans hy
  have ht := truncDiv_err (x * 2 ^ T) (d := y.toNat) (by omega)
  rw [toNat_cast y₀.le] at ht
  change |(t : ℝ) - _| ≤ 1 at ht
  have n := quot_near P₀ hx hy (by linarith)
  unfold quotError
  clear_value t
  push_cast at ht ⊢
  generalize (2 : ℝ) ^ T = P at *
  generalize (x : ℝ) = x at *
  generalize (y : ℝ) = y at *
  generalize (t : ℝ) = t at *
  generalize (ey : ℝ) = ey at *
  generalize (ex : ℝ) = ex at *
  have d : 0 < y - ey := by linarith
  have q : |x / y| ≤ (|t| + 1) / P := by
    have : |x * P / y| ≤ |t| + 1 := by tri
    rw [le_div_iff₀ P₀]
    calc _ = |x * P / y| := by rw [← abs_of_pos P₀, ← abs_mul, abs_of_pos P₀]; congr 1; ring
      _ ≤ _ := this
  have k : (|x / y| * ey + ex) * P / (y - ey) ≤ (ex + |t| / P * ey) / (y / P - ey / P) + ey / (y - ey) := by
    have : (ex + |t| / P * ey) / (y / P - ey / P) + ey / (y - ey) = ((|t| + 1) / P * ey + ex) * P / (y - ey) := by
      rw [← sub_div]; field_simp; ring
    rw [this]; gcongr
  have half : ey / (y - ey) ≤ 0.5 := by rw [div_le_iff₀ d]; linarith
  refine (abs_sub_le _ _ _).trans ((add_le_add ht (n.trans k)).trans ?_)
  linarith

/-! ## z > 0: the angle -/

theorem sqrtQ_near {x : ℚ} (hx : 0 ≤ x) (S : ℕ) : |(sqrtQ x S : ℝ) - √x * 2 ^ S| ≤ ((1 : ℚ) : ℝ) := by
  have h := sqrtQ_err hx S
  rw [Rat.cast_one, abs_le]; constructor <;> linarith [h.1, h.2]

/-- The arctangent of a quotient that is known within `d` units. -/
theorem atanFixed_near {T : ℕ} (hT : 24 ≤ T) (hT' : T ≤ 8192) {t : ℤ} {τ d : ℝ} (t₁ : |(t : ℝ)| ≤ 2 ^ T)
    (ht : |(t : ℝ) - τ * 2 ^ T| ≤ d) : |(atanFixed T t : ℝ) - arctan τ * 2 ^ T| ≤ 5 + d := by
  have P : (0 : ℝ) < 2 ^ T := by positivity
  have h := atanFixed_err hT hT' (t := t) (τ := t / 2 ^ T) (dt := 0)
    (by rw [abs_div, abs_of_pos P]; exact (div_le_one P).2 t₁) (by norm_num) (by field_simp; simp)
  have l := mul_le_mul_of_nonneg_right (arctan_lip (t / 2 ^ T) τ) P.le
  rw [← abs_of_pos P, ← abs_mul, ← abs_mul, abs_of_pos P, sub_mul, sub_mul, div_mul_cancel₀ _ P.ne'] at l
  tri

theorem truncDiv_eq (n : ℤ) (d : ℕ) : truncDiv n d =
    if n < 0 then -((n.natAbs / d : ℕ) : ℤ) else (n.natAbs / d : ℕ) := by
  unfold truncDiv roundedDiv
  simp [roundsAway, signed]

theorem truncDiv_le {n : ℤ} {d B : ℕ} (h : |n| ≤ B * d) : |truncDiv n d| ≤ B := by
  have : n.natAbs / d ≤ B := Nat.div_le_of_le_mul (by rw [mul_comm]; zify; exact h)
  rw [truncDiv_eq]
  generalize n.natAbs / d = k at *
  split_ifs <;> rw [abs_le] <;> omega

theorem le_truncDiv {n : ℤ} {d : ℕ} (hd : 0 < d) {B : ℕ} (h : (B * d : ℕ) ≤ n) : (B : ℤ) ≤ truncDiv n d := by
  have n₀ : 0 ≤ n := by omega
  have : B ≤ n.natAbs / d := (Nat.le_div_iff_mul_le hd).2 (by omega)
  rw [truncDiv_eq, ite_eq_right (by omega)]
  exact_mod_cast this

/-- The arctangent of `x/y ≤ 1` in fixed point, as the code takes it. -/
theorem arcQuot_err {T : ℕ} (hT : 24 ≤ T) (hT' : T ≤ 8192) {x y : ℤ} {X Y : ℝ}
    (hx : |(x : ℝ) - X * 2 ^ T| ≤ ((1 : ℚ) : ℝ)) (hy : |(y : ℝ) - Y * 2 ^ T| ≤ ((1 : ℚ) : ℝ)) (y₁ : 3 ≤ y)
    (h : |x| ≤ y) :
    let t := truncDiv (x * 2 ^ T) y.toNat
    |(atanFixed T t : ℝ) - arctan (X / Y) * 2 ^ T| ≤ 5 + quotError T y 1 1 t := by
  intro t
  have q := quotError_err hx hy (by omega) (by exact_mod_cast y₁)
  dsimp only at q
  have t₁ : |t| ≤ (2 ^ T : ℕ) := by
    refine truncDiv_le ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ T), Int.toNat_of_nonneg (by omega), mul_comm]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact atanFixed_near hT hT' (by exact_mod_cast t₁) (q.trans (by linarith))

theorem gaTheta_err {T : ℕ} (hT : 24 ≤ T) (hT' : T ≤ 8192) {s z : ℚ} (hz : 0 < z) (hr : 3 ≤ sqrtQ z T) :
    |((gaTheta T s z).1 : ℝ) - atan2R √z s * 2 ^ T| ≤ (gaTheta T s z).2 := by
  have P : (0 : ℝ) < 2 ^ T := by positivity
  have rt := sqrtQ_near hz.le T
  have z₀ : 0 < √(z : ℝ) := sqrt_pos.2 (by exact_mod_cast hz)
  have sr := (readQ_err s T).trans (by norm_num : (1 / 2 : ℝ) ≤ ((1 : ℚ) : ℝ))
  unfold gaTheta
  dsimp only
  generalize sqrtQ z T = r at *
  generalize nearDiv (s.num * 2 ^ T) s.den = sq at *
  have pi₁ := piQ_err T
  have pi₂ := piQ_err (T - 1)
  have e₂ : (2 : ℝ) ^ T = 2 * 2 ^ (T - 1) := by rw [← pow_succ']; congr 1; omega
  have one : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one
  split_ifs with h₁ h₂
  · -- s < 0
    have sq₀ : |sq| = -sq := abs_of_neg h₂
    rw [sq₀] at h₁ ⊢
    have sR : (sq : ℝ) ≤ -3 := by exact_mod_cast (by omega : sq ≤ -3)
    have s₀ : (s : ℝ) < 0 := by
      by_contra n
      have : 0 ≤ (s : ℝ) * 2 ^ T := mul_nonneg (not_lt.1 n) P.le
      rw [one] at sr; linarith [(abs_le.1 sr).1]
    have a := arcQuot_err hT hT' (x := r) (y := -sq) (X := √z) (Y := -s) rt
      (by push_cast; rw [show -(sq : ℝ) - -(s : ℝ) * 2 ^ T = -(sq - s * 2 ^ T) by ring, abs_neg]; exact_mod_cast sr)
      (by omega) (by rw [abs_of_nonneg (by omega)]; exact h₁)
    dsimp only at a
    have e : atan2R √z s = π - arctan (√z / -s) := by
      unfold atan2R
      rw [ite_eq_right (by linarith), ite_eq_left s₀, ite_eq_left z₀.le, div_neg, arctan_neg]; ring
    rw [e]
    generalize truncDiv (r * 2 ^ T) (-sq).toNat = t at *
    push_cast at a ⊢
    tri
  · have sq₀ : |sq| = sq := abs_of_nonneg (by omega)
    rw [sq₀] at h₁ ⊢
    have sR : (3 : ℝ) ≤ sq := by exact_mod_cast (by omega : 3 ≤ sq)
    have s₀ : 0 < (s : ℝ) := by
      by_contra n
      have : (s : ℝ) * 2 ^ T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 n) P.le
      rw [one] at sr; linarith [(abs_le.1 sr).2]
    have a := arcQuot_err hT hT' (x := r) (y := sq) rt sr (by omega) (by rw [abs_of_nonneg (by omega)]; exact h₁)
    dsimp only at a
    have e : atan2R √z s = arctan (√z / s) := by unfold atan2R; rw [ite_eq_left s₀]
    rw [e]
    generalize truncDiv (r * 2 ^ T) sq.toNat = t at *
    push_cast at a ⊢
    tri
  · have a := arcQuot_err hT hT' (x := sq) (y := r) sr rt hr (by omega)
    dsimp only at a
    rw [atan2R_swap _ _ z₀.ne', ite_eq_right (by linarith)]
    generalize truncDiv (sq * 2 ^ T) r.toNat = t at *
    push_cast at a ⊢
    have : (π / 2 - arctan (s / √z)) * 2 ^ T = π * 2 ^ (T - 1) - arctan (s / √z) * 2 ^ T := by rw [e₂]; ring
    rw [this]
    tri

/-- **`h` for `z > 0`** is within its stated bound. -/
theorem gaAngleQ_err {T : ℕ} (hT : 24 ≤ T) (hT' : T ≤ 8192) {s z : ℚ} (hz : 0 < z) (hr : 3 ≤ sqrtQ z T) :
    |((gaAngleQ T s z).1 : ℝ) - gaAngle s z * 2 ^ T| ≤ (gaAngleQ T s z).2 := by
  have h := quotError_err (gaTheta_err hT hT' (s := s) hz hr) (sqrtQ_near hz.le T) (by omega) (by exact_mod_cast hr)
  unfold gaAngleQ gaAngle
  rw [ite_eq_left (by exact_mod_cast hz)]
  exact h.trans (by linarith)

/-! ## z < 0: the logarithm of a quotient -/

theorem log_apart {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) : |log u - log v| ≤ |u - v| / m := by
  have key : ∀ a b : ℝ, m ≤ a → m ≤ b → log a - log b ≤ |a - b| / m := fun a b ha hb => by
    have a₀ : 0 < a := by linarith
    have b₀ : 0 < b := by linarith
    rw [← log_div a₀.ne' b₀.ne']
    calc _ ≤ a / b - 1 := log_le_sub_one_of_pos (by positivity)
      _ = (a - b) / b := by field_simp
      _ ≤ |a - b| / b := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  rw [abs_le]
  exact ⟨by have := key v u hv hu; rw [abs_sub_comm] at this; linarith, key u v hu hv⟩

/-- **`h` for `z < 0`** is within its stated bound, at scale `2^(T+1)`. The code returns nothing where the quotient's
error reaches the quotient; the guard bits leave far more than six units between `s` and `λ`, and in `λ` more than 3. -/
theorem gaRapidity_err {T : ℕ} (hT : 24 ≤ T) (hT' : T ≤ 2 ^ 14) {s z : ℚ} (hz : z < 0) (hl : 3 ≤ sqrtQ (-z) T)
    (hd : 6 ≤ nearDiv (s.num * 2 ^ T) s.den - sqrtQ (-z) T)
    (ha : let d := nearDiv (s.num * 2 ^ T) s.den - sqrtQ (-z) T
      let a := truncDiv ((nearDiv (s.num * 2 ^ T) s.den + sqrtQ (-z) T) * 2 ^ T) d.toNat
      quotError T d 2 2 a < a) :
    |((gaRapidity T s z).1 : ℝ) - gaAngle s z * 2 ^ (T + 1)| ≤ (gaRapidity T s z).2 := by
  have P : (0 : ℝ) < 2 ^ T := by positivity
  have z₀ : (0 : ℚ) ≤ -z := by linarith
  have lt := sqrtQ_near z₀ T
  push_cast at lt
  have sr := readQ_err s T
  have zR : (z : ℝ) < 0 := by exact_mod_cast hz
  have l₀ : 0 < √(-(z : ℝ)) := sqrt_pos.2 (by linarith)
  unfold gaRapidity gaAngle
  dsimp only at ha ⊢
  rw [ite_eq_right (by linarith)]
  generalize sqrtQ (-z) T = l at *
  generalize nearDiv (s.num * 2 ^ T) s.den = sq at *
  generalize √(-(z : ℝ)) = L at *
  have dR : (6 : ℝ) ≤ sq - l := by exact_mod_cast hd
  -- A = (s + λ)/(s - λ)
  have q := quotError_err (T := T) (x := sq + l) (y := sq - l) (X := s + L) (Y := s - L) (ex := 2) (ey := 2)
    (by push_cast; rw [add_mul]; tri) (by push_cast; rw [sub_mul]; tri) (by omega)
    (by push_cast; exact_mod_cast (by omega : 3 * 2 ≤ sq - l))
  dsimp only at q
  have a₁ : ((2 ^ T : ℕ) : ℤ) ≤ truncDiv ((sq + l) * 2 ^ T) (sq - l).toNat := by
    refine le_truncDiv (by omega) ?_
    push_cast
    rw [Int.toNat_of_nonneg (by omega), mul_comm]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  generalize truncDiv ((sq + l) * 2 ^ T) (sq - l).toNat = a at *
  have a₀ : 0 ≤ a := le_trans (by positivity) a₁
  have at' : ((a.toNat : ℕ) : ℝ) = a := toNat_cast a₀
  have lg := logFixed_spec (S := T) (by omega) hT' (a := a.toNat) (da := 0) (A := a / 2 ^ T) (by omega)
    (by rw [at']; field_simp; simp) (by simp)
  have haR : (quotError T (sq - l) 2 2 a : ℝ) < a := by exact_mod_cast ha
  generalize quotError T (sq - l) 2 2 a = ea at *
  generalize logFixed T a.toNat 0 = g at *
  have al : 0 < (a : ℝ) / 2 ^ T - ea / 2 ^ T := by rw [← sub_div]; exact div_pos (by linarith) P
  have dq : |(a : ℝ) / 2 ^ T - (s + L) / (s - L)| ≤ ea / 2 ^ T := by
    rw [show (a : ℝ) / 2 ^ T - (s + L) / (s - L) = (a - (s + L) / (s - L) * 2 ^ T) / 2 ^ T by field_simp, abs_div,
      abs_of_pos P]
    gcongr; linarith
  have ea₀ : 0 ≤ (ea : ℝ) / 2 ^ T := (abs_nonneg _).trans dq
  have mv := log_apart (u := a / 2 ^ T) (v := (s + L) / (s - L)) al (by linarith) (by linarith [(abs_le.1 dq).2])
  -- the logarithm within el
  have el : |(g.1 : ℝ) - log ((s + L) / (s - L)) * 2 ^ T| ≤ ((g.2 + ea / (a / 2 ^ T - ea / 2 ^ T) : ℚ) : ℝ) := by
    have m : |log ((a : ℝ) / 2 ^ T) * 2 ^ T - log ((s + L) / (s - L)) * 2 ^ T| ≤ ea / (a / 2 ^ T - ea / 2 ^ T) := by
      rw [← sub_mul, abs_mul, abs_of_pos P]
      calc _ ≤ (ea : ℝ) / 2 ^ T / (a / 2 ^ T - ea / 2 ^ T) * 2 ^ T :=
            mul_le_mul_of_nonneg_right (mv.trans (div_le_div_of_nonneg_right dq al.le)) P.le
        _ = _ := by rw [div_right_comm, div_mul_cancel₀ _ P.ne']
    push_cast
    exact (abs_sub_le _ _ _).trans (add_le_add lg m)
  have f := quotError_err el (ey := 1) (by push_cast; exact lt) (by omega : 0 < l) (by exact_mod_cast hl)
  dsimp only at f
  rw [show log ((s + L) / (s - L)) / (2 * L) * 2 ^ (T + 1) = log ((s + L) / (s - L)) / L * 2 ^ T by
    rw [pow_succ]; field_simp]
  exact f.trans (by linarith)

/-! ## The parts -/

theorem timesPart_err {f : ℤ × ℚ} {h : ℝ} {S : ℕ} (hf : |(f.1 : ℝ) - h * 2 ^ S| ≤ f.2) (y : ℚ) :
    |((timesPart f y).1 : ℝ) - h * y * 2 ^ S| ≤ (timesPart f y).2 := by
  have n := nearDiv_err (f.1 * y.num) y.den_pos
  have yd : ((f.1 * y.num : ℤ) : ℝ) / y.den = f.1 * y := by
    have : (y.den : ℝ) ≠ 0 := by exact_mod_cast y.den_nz
    rw [Rat.cast_def y]; push_cast; field_simp
  rw [yd] at n
  unfold timesPart
  push_cast
  have m : |(f.1 : ℝ) * y - h * y * 2 ^ S| ≤ f.2 * |(y : ℝ)| := by
    rw [show (f.1 : ℝ) * y - h * y * 2 ^ S = (f.1 - h * 2 ^ S) * y by ring, abs_mul]; gcongr
  exact (abs_sub_le _ _ _).trans ((add_le_add n m).trans (by linarith))

/-- `ga_log_core::run<W>`: `½ log q` for `y` none, else `h y`, with the bound `e` that the code's `double`s give. -/
def gaLogCore (G : ℕ) (s q z : ℚ) (y : Option ℚ) (sign : ℤ) (e : ℚ) (W : ℕ) : Approx :=
  let T := W + 12 + G
  match y with
  | none => ⟨(logExact T q).1, T + 1, (logExact T q).2⟩
  | some y =>
    if 0 < z then approxWithin (sign * (timesPart (gaAngleQ T s z) y).1) T e
    else approxWithin (sign * (timesPart (gaRapidity T s z) y).1) (T + 1) e

/-- The principal value `log(-r) = log r + π i`: its blade part. -/
def gaLogPrincipal (G : ℕ) (sign : ℤ) (W : ℕ) : Approx := ⟨sign * piQ (W + 12 + G), W + 12 + G, 1⟩

theorem gaLogScalar_holds {G W : ℕ} (hS : W + 12 + G ≤ 2 ^ 14) (hW : 16 ≤ W) {s q z : ℚ} (hq : 0 < q)
    (sign : ℤ) (e : ℚ) :
    (gaLogCore G s q z none sign e W).Holds (log q / 2) := by
  have h := logExact_spec (S := W + 12 + G) (by omega) hS hq
  unfold gaLogCore Approx.Holds
  dsimp only
  have p : (2 : ℝ) ^ (((W + 12 + G : ℕ) : ℤ) + 1) = 2 ^ (W + 12 + G) * 2 := by rw [zpow_add₀ (by norm_num)]; norm_cast
  rw [p, abs_sub_comm, show log (q : ℝ) / 2 * (2 ^ (W + 12 + G) * 2) = log q * 2 ^ (W + 12 + G) by ring]
  exact h

theorem gaLogPrincipal_holds (G W : ℕ) {sign : ℤ} (hs : sign = 1 ∨ sign = -1) :
    (gaLogPrincipal G sign W).Holds (sign * π) := by
  have h := piQ_err (W + 12 + G)
  have e : (2 : ℝ) ^ ((W : ℤ) + 12 + G) = 2 ^ (W + 12 + G) := by norm_cast
  unfold gaLogPrincipal Approx.Holds
  dsimp only
  push_cast
  rw [e]
  rcases hs with rfl | rfl <;> push_cast <;> tri

/-- **`ga_log_core` states what it computes**: the coefficient `h y` of a blade, at every precision up to 8192 bits, or
2¹⁴ for `z < 0`. `clear` is what the guard bits give: `√|z|` and `s - λ` are some units above 0. Where the quotient's
error reaches the quotient, the code returns nothing. -/
theorem gaLogBlade_holds {G W : ℕ} (hW : 16 ≤ W) {s q z y : ℚ} {sign : ℤ} (hs : sign = 1 ∨ sign = -1) {e : ℚ}
    (pos : 0 < z → W + 12 + G ≤ 8192 ∧ 3 ≤ sqrtQ z (W + 12 + G) ∧ (timesPart (gaAngleQ (W + 12 + G) s z) y).2 ≤ e)
    (neg : ¬ 0 < z → z < 0 ∧ W + 12 + G ≤ 2 ^ 14 ∧ (timesPart (gaRapidity (W + 12 + G) s z) y).2 ≤ e
      ∧ let T := W + 12 + G
        let d := nearDiv (s.num * 2 ^ T) s.den - sqrtQ (-z) T
        let a := truncDiv ((nearDiv (s.num * 2 ^ T) s.den + sqrtQ (-z) T) * 2 ^ T) d.toNat
        3 ≤ sqrtQ (-z) T ∧ 6 ≤ d ∧ quotError T d 2 2 a < a) :
    let c := gaLogCore G s q z (some y) sign e W
    c.Holds (sign * (gaAngle s z * y)) ∧ c.error ≤ 2 ^ 60 + 2 := by
  intro c
  have close : ∀ {v : ℤ × ℚ} {S : ℕ}, |(v.1 : ℝ) - gaAngle s z * y * 2 ^ S| ≤ v.2 → v.2 ≤ e
      → (approxWithin (sign * v.1) S e).Holds (sign * (gaAngle s z * y))
        ∧ (approxWithin (sign * v.1) S e).error ≤ 2 ^ 60 + 2 := by
    intro v S h he
    have b := h.trans (by exact_mod_cast he : ((v.2 : ℚ) : ℝ) ≤ e)
    refine approxWithin_holds (by exact_mod_cast (abs_nonneg _).trans b) ?_
    generalize gaAngle s z * y = t at *
    rcases hs with rfl | rfl
    · push_cast; rw [one_mul, one_mul]; exact b
    · push_cast; tri
  change (gaLogCore G s q z (some y) sign e W).Holds _ ∧ (gaLogCore G s q z (some y) sign e W).error ≤ _
  unfold gaLogCore
  dsimp only
  split_ifs with h
  · obtain ⟨hT, hr, he⟩ := pos h
    exact close (timesPart_err (gaAngleQ_err (by omega) hT h hr) y) he
  · obtain ⟨hz, hT, he, hl, hd, ha⟩ := neg h
    exact close (timesPart_err (gaRapidity_err (by omega) hT hz hl hd ha) y) he

/-! ## The formula is the logarithm -/

theorem atan2R_cos_sin {x y : ℝ} (hy : 0 < y) :
    √(x ^ 2 + y ^ 2) * cos (atan2R y x) = x ∧ √(x ^ 2 + y ^ 2) * sin (atan2R y x) = y
      ∧ 0 < atan2R y x := by
  have r₀ : 0 < x ^ 2 + y ^ 2 := by positivity
  have e : √(1 + (x / y) ^ 2) = √(x ^ 2 + y ^ 2) / y := by
    rw [show 1 + (x / y) ^ 2 = (x ^ 2 + y ^ 2) / y ^ 2 by field_simp; ring, sqrt_div r₀.le, sqrt_sq hy.le]
  have rp := sqrt_pos.2 r₀
  rw [atan2R_swap _ _ hy.ne', ite_eq_right (by linarith), cos_pi_div_two_sub, sin_pi_div_two_sub,
    sin_arctan, cos_arctan, e]
  refine ⟨by field_simp, by field_simp, ?_⟩
  linarith [arctan_lt_pi_div_two (x / y)]

/-- **The formula is a logarithm**: with `l = ½ log(s² + z)` and `h`, `exp(l + y h) = e^l (C + S y h)` is `s + y`, where
`(y h)² = -z h²`. -/
theorem gaLog_exp {s z : ℝ} (hq : 0 < s ^ 2 + z) (hs : z < 0 → 0 < s) (hz : z ≠ 0) :
    exp (log (s ^ 2 + z) / 2) * gaCos (z * gaAngle s z ^ 2) = s
      ∧ exp (log (s ^ 2 + z) / 2) * gaSin (z * gaAngle s z ^ 2) * gaAngle s z = 1 := by
  have el : exp (log (s ^ 2 + z) / 2) = √(s ^ 2 + z) := by
    rw [← log_sqrt hq.le, exp_log (sqrt_pos.2 hq)]
  rw [el]
  rcases lt_or_gt_of_ne hz with h | h
  · -- z < 0: the rapidity u = ½ log((s + λ)/(s - λ))
    have L₀ : 0 < √(-z) := sqrt_pos.2 (by linarith)
    have L₂ : √(-z) ^ 2 = -z := sq_sqrt (by linarith)
    have s₀ := hs h
    unfold gaAngle
    rw [ite_eq_right (by linarith)]
    set L := √(-z)
    have zL : z = -L ^ 2 := by linarith
    have sL : 0 < s - L := by nlinarith
    have A₁ : 1 < (s + L) / (s - L) := by rw [lt_div_iff₀ sL]; linarith
    set A := (s + L) / (s - L) with hA
    have u₀ : 0 < log A / 2 := by have := log_pos A₁; linarith
    have arg : z * (log A / (2 * L)) ^ 2 = -(log A / 2) ^ 2 := by rw [zL]; field_simp
    have E : exp (log A / 2) = √A := by rw [← log_sqrt (by linarith), exp_log (sqrt_pos.2 (by linarith))]
    have Q : √(s ^ 2 + z) = √(s + L) * √(s - L) := by rw [zL, ← sqrt_mul (by linarith)]; congr 1; ring
    have qA : √A = √(s + L) / √(s - L) := by rw [hA, sqrt_div (by linarith)]
    have a₂ : √(s + L) ^ 2 = s + L := sq_sqrt (by linarith)
    have b₂ : √(s - L) ^ 2 = s - L := sq_sqrt sL.le
    have a₀ : 0 < √(s + L) := sqrt_pos.2 (by linarith)
    have b₀ : 0 < √(s - L) := sqrt_pos.2 sL
    have n₀ : ¬ 0 ≤ -(log A / 2) ^ 2 := by have := sq_pos_of_pos u₀; linarith
    have n₁ : -(log A / 2) ^ 2 ≠ 0 := by have := sq_pos_of_pos u₀; linarith
    have n₂ : ¬ 0 < -(log A / 2) ^ 2 := by have := sq_pos_of_pos u₀; linarith
    unfold gaCos gaSin
    rw [arg, ite_eq_right n₀, ite_eq_right n₁, ite_eq_right n₂, neg_neg, sqrt_sq u₀.le, cosh_eq, sinh_eq,
      exp_neg, E, Q, qA]
    have u : log A ≠ 0 := by linarith
    generalize √(s + L) = a at *
    generalize √(s - L) = b at *
    constructor
    · field_simp; linarith
    · field_simp; linarith
  · have L₀ : 0 < √z := sqrt_pos.2 h
    have L₂ : √z ^ 2 = z := sq_sqrt h.le
    obtain ⟨c, d, t₀⟩ := atan2R_cos_sin (x := s) L₀
    rw [L₂] at c d
    unfold gaAngle
    rw [ite_eq_left h]
    set t := atan2R √z s
    have arg : z * (t / √z) ^ 2 = t ^ 2 := by rw [div_pow, L₂]; field_simp
    have p := sq_pos_of_pos t₀
    unfold gaCos gaSin
    rw [arg, ite_eq_left p.le, ite_eq_right p.ne', ite_eq_left p, sqrt_sq t₀.le]
    refine ⟨c, ?_⟩
    rw [show √(s ^ 2 + z) * (sin t / t) * (t / √z) = √(s ^ 2 + z) * sin t / √z by field_simp, d]
    exact div_self L₀.ne'

end Libq

end
