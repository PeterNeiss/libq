module

public import Libq.DDExp
public import Libq.LogKernel

/-!
# ln of the double-double tier

`log_reduce`, `lean::log_of` and `full::log_of` (include/q/math/detail/dd.hpp): x = 2^m·f with f in [0.75, 1.5), c = j/128
the table point nearest f, and ln x = m·ln 2 + ln c + 2·atanh s with s = (f − c)/(f + c). In every build the values lie
within the kernels' bounds, which grow with |m|.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorRing α] (b : Machine α)

/-- `log_steps`: m and 128c. The code adds half of the mantissa's range to the bits and reads the exponent. -/
def logScale (x : α) : ℤ := let e := Int.log 2 x; if x / 2 ^ e < 3 / 2 then e else e + 1
def logPoint (x : α) : ℤ := b.nint (x / 2 ^ logScale x * 128)

/-- `log_reduce`: s. -/
def ddLogRest (x : DD α) : DD α :=
  let f := b.ddScale x (-logScale x.hi)
  let c : α := (b.logPoint x.hi : α) / 128
  b.ddDiv (b.fastTwoSum (b.rnd (f.hi - c)) f.lo) (b.ddAddOne f c)

/-- The coefficients 1/(2k + 1). -/
def atanhCoef (k : ℕ) : α := b.rnd (1 / ((2 * k + 1 : ℕ) : α))

/-- `lean::log_of`: of m, s and ln c. -/
def leanLogOf (m : ℤ) (s l : DD α) : DD α :=
  let z := b.rnd (s.hi * s.hi)
  let t := 2 * b.rnd (b.rnd (s.hi * z) * b.horner b.atanhCoef z 3 1)
  let a := b.twoProd (m : α) b.ddLn2.hi
  let s₁ := b.fastTwoSum a.hi l.hi
  let s₂ := b.fastTwoSum s₁.hi (2 * s.hi)
  b.fastTwoSum s₂.hi (b.rnd (b.rnd (b.rnd (b.rnd (s₁.lo + s₂.lo) + b.rnd (a.lo + b.prod 40 (m : α) b.ddLn2.lo))
    + b.rnd (l.lo + 2 * s.lo)) + t))

/-- `full::log_of`. -/
def fullAtanh (s : DD α) : DD α :=
  let z := b.ddSqr s
  let p := b.ddAddBigOne (b.ddInv 5) (b.rnd (z.hi * b.horner b.atanhCoef z.hi 3 3))
  let p := b.ddAddBig (b.ddInv 3) (b.ddMul z p)
  b.ddAddBig s (b.ddMul (b.ddMul s z) p)
def fullLogOf (m : ℤ) (s l : DD α) : DD α :=
  let p := b.fullAtanh s
  b.ddAdd (b.ddAdd (b.ddMulOne b.ddLn2 (m : α)) l) ⟨2 * p.hi, 2 * p.lo⟩

def leanLog (x : DD α) : DD α := b.leanLogOf (logScale x.hi) (b.ddLogRest x) (b.logTable (b.logPoint x.hi).toNat)
def fullLog (x : DD α) : DD α := b.fullLogOf (logScale x.hi) (b.ddLogRest x) (b.logTable (b.logPoint x.hi).toNat)

/-- `log_bound`: `log_abs + log_per·|v|`. -/
def ddLogBound (Abs Per v : α) : α := b.rnd (Abs + b.prod 41 Per |v|)

end Machine

/-! ## The reduction -/

/-- The scaled argument lies in [¾, 3/2), and the table's point within 1/256 of it. -/
theorem logScale_spec (b : Build) {x : ℝ} (hx : 0 < x) :
    3 / 4 ≤ x / 2 ^ Machine.logScale x ∧ x / 2 ^ Machine.logScale x < 3 / 2 ∧ 96 ≤ b.logPoint x ∧ b.logPoint x ≤ 192
      ∧ |x / 2 ^ Machine.logScale x - (b.logPoint x : ℝ) / 128| ≤ 1 / 256 := by
  have l₁ := Int.zpow_log_le_self (b := 2) (by norm_num) hx
  have l₂ := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x
  push_cast at l₁ l₂
  have range : 3 / 4 ≤ x / 2 ^ Machine.logScale x ∧ x / 2 ^ Machine.logScale x < 3 / 2 := by
    unfold Machine.logScale
    dsimp only
    set e := Int.log 2 x
    have P : (0 : ℝ) < 2 ^ e := by positivity
    have Q : (2 : ℝ) ^ (e + 1) = 2 ^ e * 2 := by rw [zpow_add₀ (by norm_num)]; norm_num
    split_ifs with h
    · exact ⟨by rw [le_div_iff₀ P]; linarith, h⟩
    · rw [not_lt, le_div_iff₀ P] at h
      rw [Q] at l₂ ⊢
      constructor
      · rw [le_div_iff₀ (by positivity)]; linarith
      · rw [div_lt_iff₀ (by positivity)]; linarith
  have near := b.nint_near (x / 2 ^ Machine.logScale x * 128)
  change |_ - ((b.logPoint x : ℤ) : ℝ)| ≤ _ at near
  obtain ⟨r₁, r₂⟩ := range
  obtain ⟨n₁, n₂⟩ := abs_le.1 near
  refine ⟨r₁, r₂, ?_, ?_, ?_⟩
  · have : (95 : ℝ) < (b.logPoint x : ℤ) := by linarith
    have : (95 : ℤ) < b.logPoint x := by exact_mod_cast this
    omega
  · have : ((b.logPoint x : ℤ) : ℝ) < 193 := by linarith
    have : b.logPoint x < 193 := by exact_mod_cast this
    omega
  · rw [abs_le]; constructor <;> linarith

theorem Mult.le_abs {e : ℤ} {x : ℝ} (h : Mult e x) (hx : x ≠ 0) : 2 ^ e ≤ |x| := by
  obtain ⟨n, rfl⟩ := h
  have hn : n ≠ 0 := by rintro rfl; simp at hx
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have : (0 : ℝ) < 2 ^ e := by positivity
  nlinarith

/-- **The reduced argument** s = (φ − c)/(φ + c), for x = 2^m·φ: within `0.07·U²`. -/
theorem logRest_err (b : Build) {x : DD ℝ} (hx : x.Ok) (x₀ : 0 < x.hi) :
    let φ := x.val / 2 ^ Machine.logScale x.hi
    let c := (b.logPoint x.hi : ℝ) / 128
    (b.ddLogRest x).Ok ∧ 0.7499 ≤ φ ∧ φ ≤ 1.5001 ∧ |(φ - c) / (φ + c)| ≤ 0.002612
      ∧ |(b.ddLogRest x).val - (φ - c) / (φ + c)| ≤ 0.07 / 2 ^ 106 := by
  intro φ c
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  obtain ⟨f₁, f₂, j₁, j₂, n₁⟩ := logScale_spec b x₀
  set m := Machine.logScale x.hi with hm
  have P : (0 : ℝ) < 2 ^ m := by positivity
  set d := x.hi / 2 ^ m with hd
  have dz : x.hi * 2 ^ (-m) = d := by rw [hd, zpow_neg]; rfl
  -- the scaled high part is exact
  have dd : IsDouble d ∧ IsDouble (U * d) := by
    obtain ⟨n, e, hn, he, hxe⟩ := hx.hi
    have form : d = n * 2 ^ (e - m) := by rw [hd, hxe, zpow_sub₀ (by norm_num)]; ring
    have e₁ : -54 ≤ e - m := by
      by_contra hc
      have t₁ : (2 : ℝ) ^ (e - m) ≤ 2 ^ (-55 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have t₂ : (n : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (le_abs_self n).trans hn.le
      have t₃ : d ≤ 2 ^ 53 * 2 ^ (-55 : ℤ) := by rw [form]; gcongr
      norm_num at t₃; linarith
    refine ⟨⟨n, e - m, hn, by omega, form⟩, ⟨n, e - m - 53, hn, by omega, ?_⟩⟩
    rw [form, U, zpow_sub₀ (by norm_num) (e - m) 53, zpow_neg]; ring
  have d₀ : 0 ≤ d := by linarith
  -- the scaled argument
  set f := b.ddScale x (-m) with hf
  have fh : f.hi = d := by change b.rnd (x.hi * 2 ^ (-m)) = d; rw [dz, b.rnd_eq dd.1]
  have fl : |f.lo - x.lo * 2 ^ (-m)| ≤ η := b.rnd_mul_zpow hx.lo (-m)
  have fl' : |f.lo| ≤ U * d := by
    have h₁ : |x.lo * 2 ^ (-m)| ≤ U * d := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-m)), ← dz, ← mul_assoc]
      have := hx.small; rw [abs_of_pos x₀] at this; gcongr
    obtain ⟨h₂, h₃⟩ := abs_le.1 h₁
    have h₄ := b.rnd_mono h₂
    have h₅ := b.rnd_mono h₃
    rw [b.rnd_neg, b.rnd_eq dd.2] at h₄
    rw [b.rnd_eq dd.2] at h₅
    exact abs_le.2 ⟨h₄, h₅⟩
  have fOk : f.Ok := ⟨by rw [fh]; exact dd.1, b.rnd_double _, by rw [fh, abs_of_nonneg d₀]; exact fl'⟩
  have φf : |f.val - φ| ≤ η := by
    have : f.val - φ = f.lo - x.lo * 2 ^ (-m) := by
      unfold DD.val; rw [fh]
      change d + f.lo - (x.hi + x.lo) / 2 ^ m = _
      rw [hd, zpow_neg]; ring
    rw [this]; exact fl
  -- the table's point
  have c₁ : 0.75 ≤ c := by
    have : (96 : ℝ) ≤ (b.logPoint x.hi : ℤ) := by exact_mod_cast j₁
    change 0.75 ≤ ((b.logPoint x.hi : ℤ) : ℝ) / 128
    linarith
  have c₂ : c ≤ 1.5 := by
    have : ((b.logPoint x.hi : ℤ) : ℝ) ≤ 192 := by exact_mod_cast j₂
    change ((b.logPoint x.hi : ℤ) : ℝ) / 128 ≤ 1.5
    linarith
  change |d - c| ≤ 1 / 256 at n₁
  have cm : Mult (-7) c := ⟨b.logPoint x.hi, by change _ / 128 = _; norm_num; ring⟩
  have cd : IsDouble c := cm.double (by norm_num) (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
  have dm : Mult (-53) d := dd.1.multiple_of (by rw [abs_of_nonneg d₀]; norm_num; linarith)
  have diff : IsDouble (d - c) := (dm.sub (cm.mono (by norm_num))).double (by norm_num) (by norm_num; linarith)
  have leads : Leads (d - c) f.lo := by
    by_cases h : d - c = 0
    · exact .inr (.inl h)
    refine .inl ?_
    rcases le_or_gt 1 d with h₁ | h₁
    · have := (dd.1.multiple_of (t := -52) (by rw [abs_of_nonneg d₀]; norm_num; exact h₁))
      have := (Mult.sub this (cm.mono (by norm_num))).le_abs h
      norm_num at this; rw [hU] at fl'; linarith
    · have := (dm.sub (cm.mono (by norm_num))).le_abs h
      norm_num at this; rw [hU] at fl'; linarith
  obtain ⟨o₁, o₂, o₃⟩ := b.fastTwoSum_spec diff fOk.lo leads
  set N := b.fastTwoSum (d - c) f.lo
  obtain ⟨q₁, q₂⟩ := b.ddAddOne_err fOk cd (by
    rw [fh, abs_of_nonneg d₀, abs_of_pos (by linarith : 0 < c), abs_of_pos (by linarith : 0 < d + c)]
    have := Build.slack_pos; linarith)
  set D := b.ddAddOne f c
  have shape : b.ddLogRest x = b.ddDiv N D := by
    change b.ddDiv (b.fastTwoSum (b.rnd (f.hi - c)) f.lo) D = _
    rw [fh, b.rnd_eq diff]
  rw [shape]
  have Nv : N.val = f.val - c := by rw [o₂]; unfold DD.val; rw [fh]; ring
  rw [fh, abs_of_nonneg d₀, abs_of_pos (by linarith : 0 < c), UU_val] at q₂
  have fv : |f.val - d| ≤ 1.7e-16 := by
    have : f.val - d = f.lo := by unfold DD.val; rw [fh]; ring
    rw [this]; rw [hU] at fl'; linarith
  obtain ⟨a₁, a₂⟩ := abs_le.1 fv
  obtain ⟨a₃, a₄⟩ := abs_le.1 φf
  obtain ⟨a₅, a₆⟩ := abs_le.1 n₁
  have ηs : η ≤ 1e-20 := by norm_num at hη' ⊢; linarith
  have φ₁ : 0.7499 ≤ φ := by linarith
  have φ₂ : φ ≤ 1.5001 := by linarith
  have sum₁ : 1.49608 ≤ φ + c := by linarith
  have sP : 0 < φ + c := by linarith
  have s₁ : |φ - c| ≤ 0.00390626 := by rw [abs_le]; constructor <;> linarith
  have small : |(φ - c) / (φ + c)| ≤ 0.002612 := by
    rw [abs_div, abs_of_pos sP, div_le_iff₀ sP]; linarith
  -- the divisor
  obtain ⟨a₇, a₈⟩ := abs_le.1 q₂
  have Dv : 1.49 ≤ D.val ∧ D.val ≤ 3.001 := by constructor <;> linarith
  have Dh := q₁.hi_near
  rw [abs_of_pos (by linarith [Dv.1] : 0 < D.val), hU] at Dh
  obtain ⟨a₉, b₁⟩ := abs_le.1 Dh
  have Dh₁ : 1.48 ≤ D.hi := by linarith [Dv.1, Dv.2]
  have Dh₂ : D.hi ≤ 3.01 := by linarith [Dv.1, Dv.2]
  have Da : |D.hi| = D.hi := abs_of_pos (by linarith)
  -- the quotient against the exact one
  have Ns : |N.hi| ≤ 0.003907 := by
    have h₁ := o₁.hi_le
    rw [Nv, hU] at h₁
    have h₂ : |f.val - c| ≤ 0.00390626 := by rw [abs_le]; constructor <;> linarith
    linarith [abs_nonneg (f.val - c)]
  have quot : (b.ddDiv N D).Ok ∧ |(b.ddDiv N D).val * D.val - N.val| ≤ 0.085 / 2 ^ 106 := by
    rcases le_total |N.hi| (1 / 2 ^ 200) with h | h
    · obtain ⟨t₁, t₂⟩ := b.ddDiv_small o₁ q₁ h (by rw [Da]; linarith) (by rw [Da]; linarith)
      refine ⟨t₁, (abs_sub _ _).trans ?_⟩
      have t₃ := abs_mul_le t₂ (by rw [abs_of_pos (by linarith [Dv.1])]; exact Dv.2 : |D.val| ≤ 3.001)
      have t₄ := o₁.val_le
      rw [hU] at t₄
      norm_num at *; linarith
    · have small₁ : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 2 ^ 200 := by
        rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have big₁ : (4 : ℝ) ≤ 2 ^ (400 : ℤ) := by
        calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
          _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have one₁ : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
      obtain ⟨t₁, t₂⟩ := b.ddDiv_err o₁ q₁ (.inr (small₁.trans h))
        (by rw [Da]; exact small₁.trans (one₁.trans (by linarith only [Dh₁])))
        (by rw [Da]; exact le_trans (by linarith only [Dh₂]) big₁)
      rw [UU_val] at t₂
      exact ⟨t₁, by linarith⟩
  obtain ⟨t₁, t₂⟩ := quot
  refine ⟨t₁, φ₁, φ₂, small, ?_⟩
  set S := (b.ddDiv N D).val
  have Sb : |S| ≤ 0.00263 := by
    have h₁ : |S * D.val| ≤ |N.val| + |S * D.val - N.val| := by
      calc |S * D.val| = |N.val + (S * D.val - N.val)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have h₂ := o₁.val_le
    rw [hU] at h₂
    rw [abs_mul, abs_of_pos (by linarith [Dv.1] : 0 < D.val)] at h₁
    have h₃ : |S| * 1.49 ≤ |S| * D.val := by gcongr; exact Dv.1
    norm_num at t₂; linarith
  have key : |S * (φ + c) - (φ - c)| ≤ 0.104 / 2 ^ 106 := by
    have e : S * (φ + c) - (φ - c) = (S * D.val - N.val) - S * (D.val - (f.val + c)) - S * (f.val - φ) + (f.val - φ) := by
      rw [Nv]; ring
    have h₁ : |S * (D.val - (f.val + c))| ≤ 0.00263 * (2.01 * (1 / 2 ^ 106) * (d + c)) := abs_mul_le Sb q₂
    have h₂ : |S * (f.val - φ)| ≤ 0.00263 * η := abs_mul_le Sb φf
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
    norm_num at *; linarith
  have e : S - (φ - c) / (φ + c) = (S * (φ + c) - (φ - c)) / (φ + c) := by field_simp
  rw [e, abs_div, abs_of_pos sP, div_le_iff₀ sP]
  linarith

/-! ## The series -/

def atanhA (k : ℕ) : ℚ := 1 / ((2 * k + 1 : ℕ) : ℚ)
/-- What |s| is bounded by, with its roundings. -/
def sLog : ℚ := 2613 / 1000000

theorem atanhCoef_err (b : Build) {k : ℕ} (hk : k < 10) :
    |b.atanhCoef k - (atanhA k : ℚ)| ≤ (coefErr (2 * k + 1) : ℚ) * |((atanhA k : ℚ) : ℝ)| := by
  have h := coef_err b 0 (den := 2 * k + 1) (by omega) (by omega)
  rw [pow_zero] at h
  unfold atanhA Machine.atanhCoef; push_cast at h ⊢; exact h

theorem atanhTail_err (b : Build) {z z' : ℝ} (hz : |z| ≤ (sLog ^ 2 : ℚ)) (hz' : |z' - z| ≤ ((2 * u : ℚ) : ℝ) * (sLog ^ 2 : ℚ)) :
    (|polyFrom (fun k => ((atanhA k : ℚ) : ℝ)) z 3 1| ≤ 0.333335
      ∧ |b.horner b.atanhCoef z' 3 1 - polyFrom (fun k => ((atanhA k : ℚ) : ℝ)) z 3 1| ≤ 0.66668 * U)
    ∧ (|polyFrom (fun k => ((atanhA k : ℚ) : ℝ)) z 3 3| ≤ 0.14286
      ∧ |b.horner b.atanhCoef z' 3 3 - polyFrom (fun k => ((atanhA k : ℚ) : ℝ)) z 3 3| ≤ 0.28572 * U) := by
  have hR : (0 : ℚ) ≤ sLog ^ 2 := by unfold sLog; norm_num
  have h := fun j => horner_err b (c := b.atanhCoef) (a := atanhA) (e := fun k => coefErr (2 * k + 1)) hR
    (by unfold u; norm_num) (fun k => coefErr_nonneg _) hz hz' 3 j
  have h₁ := h 1 fun i hi => atanhCoef_err b (by omega)
  have h₃ := h 3 fun i hi => atanhCoef_err b (by omega)
  have v₁ : (hornerBound atanhA (fun k => coefErr (2 * k + 1)) (sLog ^ 2) (2 * u) 3 1).1 ≤ 333335 / 1000000
      ∧ (hornerBound atanhA (fun k => coefErr (2 * k + 1)) (sLog ^ 2) (2 * u) 3 1).2 ≤ 66668 / 100000 * u := by decide +kernel
  have v₃ : (hornerBound atanhA (fun k => coefErr (2 * k + 1)) (sLog ^ 2) (2 * u) 3 3).1 ≤ 14286 / 100000
      ∧ (hornerBound atanhA (fun k => coefErr (2 * k + 1)) (sLog ^ 2) (2 * u) 3 3).2 ≤ 28572 / 100000 * u := by decide +kernel
  have cast := fun {x y : ℚ} (h : x ≤ y) => (Rat.cast_le (K := ℝ)).2 h
  have w₁ := cast v₁.1; have w₂ := cast v₁.2; have w₃ := cast v₃.1; have w₄ := cast v₃.2
  rw [Rat.cast_mul, u_cast] at w₂ w₄
  exact ⟨⟨h₁.1.trans (w₁.trans (by norm_num)), h₁.2.trans (w₂.trans (by norm_num))⟩,
    ⟨h₃.1.trans (w₃.trans (by norm_num)), h₃.2.trans (w₄.trans (by norm_num))⟩⟩

theorem sLog_val : ((sLog ^ 2 : ℚ) : ℝ) = 6.827769e-6 := by norm_num [sLog]

/-- The series' first terms move with `s` far less than `s` itself. -/
theorem atanh_terms_lip {x y : ℝ} (hx : |x| ≤ 0.002613) (hy : |y| ≤ 0.002613) :
    |x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 - (y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7)| ≤ |x - y| * 6.8279e-6 := by
  have xx : |x ^ 2| ≤ 6.827769e-6 := by rw [abs_pow]; calc _ ≤ (0.002613 : ℝ) ^ 2 := by gcongr
                                          _ = _ := by norm_num
  have yy : |y ^ 2| ≤ 6.827769e-6 := by rw [abs_pow]; calc _ ≤ (0.002613 : ℝ) ^ 2 := by gcongr
                                          _ = _ := by norm_num
  have xy : |x * y| ≤ 6.827769e-6 := (abs_mul_le hx hy).trans (by norm_num)
  have e : x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 - (y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7)
      = (x - y) * ((x ^ 2 + x * y + y ^ 2) / 3 + (x ^ 2 * x ^ 2 + x ^ 2 * (x * y) + x ^ 2 * y ^ 2 + x * y * y ^ 2 + y ^ 2 * y ^ 2) / 5
        + (x ^ 2 * x ^ 2 * x ^ 2 + x ^ 2 * x ^ 2 * (x * y) + x ^ 2 * x ^ 2 * y ^ 2 + x ^ 2 * (x * y) * y ^ 2 + x ^ 2 * y ^ 2 * y ^ 2
          + x * y * y ^ 2 * y ^ 2 + y ^ 2 * y ^ 2 * y ^ 2) / 7) := by ring
  rw [e, abs_mul]
  gcongr
  generalize x ^ 2 = a at *
  generalize y ^ 2 = c at *
  generalize x * y = d at *
  have two : ∀ {p q : ℝ}, |p| ≤ 6.827769e-6 → |q| ≤ 6.827769e-6 → |p * q| ≤ 4.67e-11 := fun hp hq =>
    (abs_mul_le hp hq).trans (by norm_num)
  have three : ∀ {p q r : ℝ}, |p| ≤ 6.827769e-6 → |q| ≤ 6.827769e-6 → |r| ≤ 6.827769e-6 → |p * q * r| ≤ 4e-16 := fun hp hq hr =>
    (abs_mul_le (two hp hq) hr).trans (by norm_num)
  have t₁ := abs_le.1 xx; have t₂ := abs_le.1 yy; have t₃ := abs_le.1 xy
  have q₁ := abs_le.1 (two xx xx); have q₂ := abs_le.1 (two xx xy); have q₃ := abs_le.1 (two xx yy)
  have q₄ := abs_le.1 (two xy yy); have q₅ := abs_le.1 (two yy yy)
  have r₁ := abs_le.1 (three xx xx xx); have r₂ := abs_le.1 (three xx xx xy); have r₃ := abs_le.1 (three xx xx yy)
  have r₄ := abs_le.1 (three xx xy yy); have r₅ := abs_le.1 (three xx yy yy); have r₆ := abs_le.1 (three xy yy yy)
  have r₇ := abs_le.1 (three yy yy yy)
  rw [abs_le]
  constructor <;> linarith [t₁.1, t₁.2, t₂.1, t₂.2, t₃.1, t₃.2, q₁.1, q₁.2, q₂.1, q₂.2, q₃.1, q₃.2, q₄.1, q₄.2, q₅.1, q₅.2,
    r₁.1, r₁.2, r₂.1, r₂.2, r₃.1, r₃.2, r₄.1, r₄.2, r₅.1, r₅.2, r₆.1, r₆.2, r₇.1, r₇.2]

/-- The lean kernel's tail, 2·(atanh s − s) in double. -/
theorem leanAtanh_err (b : Build) {s : DD ℝ} (hs : s.Ok) (hv : |s.val| ≤ 0.0026121) :
    let z := b.rnd (s.hi * s.hi)
    let t := 2 * b.rnd (b.rnd (s.hi * z) * b.horner b.atanhCoef z 3 1)
    IsDouble t ∧ |t - (log ((1 + s.val) / (1 - s.val)) - 2 * s.val)| ≤ 1.1e-7 * U ∧ |t| ≤ 1e-5 * |s.hi| + 10 * η ∧ |t| ≤ 1.2e-8 := by
  intro z t
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have hi := hs.hi_le
  have hl := hs.small
  have hp : |s.hi| ≤ 0.0026122 := by rw [hU] at hi; linarith
  have pp : |s.hi * s.hi| ≤ 6.82359e-6 := (abs_mul_le hp hp).trans (by norm_num)
  have z₁ := b.rnd_err (s.hi * s.hi)
  change |z - _| ≤ _ at z₁
  have z₂ : |z - s.hi * s.hi| ≤ 6.8236e-6 * U := by rw [hU] at *; linarith
  obtain ⟨⟨g₁, g₂⟩, -⟩ := atanhTail_err b (z := s.hi * s.hi) (z' := z) (by rw [sLog_val]; linarith)
    (z₂.trans (by rw [sLog_val]; push_cast; rw [u_cast]; linarith [U_pos]))
  set p := s.hi
  set g := b.horner b.atanhCoef z 3 1
  set G := polyFrom (fun k => ((atanhA k : ℚ) : ℝ)) (p * p) 3 1 with hG
  have P := abs_nonneg p
  have z₃ : |z| ≤ 6.8236e-6 := by have := abs_sub_abs_le_abs_sub z (p * p); rw [hU] at z₂; linarith
  have g₃ : |g| ≤ 0.333336 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
  have pz := abs_mul_le (le_refl |p|) z₃
  have c₁ := b.rnd_err (p * z)
  set c := b.rnd (p * z)
  have c₂ : |c - p * z| ≤ 6.8237e-6 * U * |p| + η := by rw [hU] at *; linarith
  have q : |c * g - p * (p * p) * G| ≤ 2.385e-8 * U ∧ |c * g| ≤ 2.275e-6 * |p| + η := by
    have m₁ := abs_mul_le c₂ g₃
    have m₂ := abs_mul_le (abs_mul_le (le_refl |p|) z₂) g₃
    have m₃ := abs_mul_le (abs_mul_le (le_refl |p|) pp) g₂
    have m₄ := abs_mul_le pz g₃
    have s₁ : |c * g - p * (p * p) * G| ≤ |(c - p * z) * g| + |p * (z - p * p) * g| + |p * (p * p) * (g - G)| := by
      calc _ = |(c - p * z) * g + p * (z - p * p) * g + p * (p * p) * (g - G)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have s₂ : |c * g| ≤ |(c - p * z) * g| + |p * z * g| := by
      calc _ = |(c - p * z) * g + p * z * g| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at *
    constructor <;> linarith
  obtain ⟨q₁, q₂⟩ := q
  have y₁ := b.rnd_err (c * g)
  have y₂ := abs_sub_abs_le_abs_sub (b.rnd (c * g)) (c * g)
  have dt : IsDouble t := by
    have := (b.rnd_double (c * g)).mul_zpow (k := 1) (by norm_num)
    rwa [zpow_one, mul_comm] at this
  have ta : |t| = 2 * |b.rnd (c * g)| := by change |2 * b.rnd (c * g)| = _; rw [abs_mul, abs_two]
  have t₁ : |t| ≤ 1e-5 * |p| + 10 * η := by rw [ta]; rw [hU] at *; linarith
  refine ⟨dt, ?_, t₁, by rw [ta]; rw [hU] at *; linarith⟩
  have S : p * (p * p) * G = p ^ 3 / 3 + p ^ 5 / 5 + p ^ 7 / 7 := by
    rw [hG, polyFrom_eq]; norm_num [Finset.sum_range_succ, atanhA]; ring
  have lip := atanh_terms_lip (x := p) (y := s.val) (by linarith) (by linarith)
  have pv : |p - s.val| ≤ 0.0026148 * U := by
    have := hs.hi_near
    change |p - s.val| ≤ _ at this
    rw [hU] at *; linarith
  have t₂ := log_sub_atanhSum 5 (x := s.val) (by linarith)
  have t₃ : 2 * |s.val| ^ (2 * 5 + 1) / (1 - |s.val|) ≤ 1e-12 * U := by
    calc _ ≤ 2 * (0.0026121 : ℝ) ^ (2 * 5 + 1) / (1 - 0.0026121) := by gcongr
      _ ≤ _ := by rw [hU]; norm_num
  have t₄ : |s.val ^ 9 / 9| ≤ 5.7e-9 * U := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    calc _ ≤ (0.0026121 : ℝ) ^ 9 / 9 := by gcongr
      _ ≤ _ := by rw [hU]; norm_num
  have S₅ : atanhSum 5 s.val = s.val + s.val ^ 3 / 3 + s.val ^ 5 / 5 + s.val ^ 7 / 7 + s.val ^ 9 / 9 := by
    norm_num [atanhSum, Finset.sum_range_succ]
  have split : t - (log ((1 + s.val) / (1 - s.val)) - 2 * s.val) = 2 * ((b.rnd (c * g) - c * g) + (c * g - p * (p * p) * G)
      + (p ^ 3 / 3 + p ^ 5 / 5 + p ^ 7 / 7 - (s.val ^ 3 / 3 + s.val ^ 5 / 5 + s.val ^ 7 / 7)) - s.val ^ 9 / 9)
      - (log ((1 + s.val) / (1 - s.val)) - 2 * atanhSum 5 s.val) := by
    rw [S, S₅]; change 2 * b.rnd (c * g) - _ = _; ring
  rw [split]
  have k₁ := abs_sub ((b.rnd (c * g) - c * g) + (c * g - p * (p * p) * G)
    + (p ^ 3 / 3 + p ^ 5 / 5 + p ^ 7 / 7 - (s.val ^ 3 / 3 + s.val ^ 5 / 5 + s.val ^ 7 / 7))) (s.val ^ 9 / 9)
  have k₂ := abs_add_le ((b.rnd (c * g) - c * g) + (c * g - p * (p * p) * G))
    (p ^ 3 / 3 + p ^ 5 / 5 + p ^ 7 / 7 - (s.val ^ 3 / 3 + s.val ^ 5 / 5 + s.val ^ 7 / 7))
  have k₃ := abs_add_le (b.rnd (c * g) - c * g) (c * g - p * (p * p) * G)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  rw [hU] at *
  linarith

/-! ## The lean kernel -/

/-- What both kernels know of their operands: the power of 2, the reduced argument, and the table's ln c. -/
structure LogInput (m : ℤ) (s l : DD ℝ) (c : ℝ) : Prop where
  m_le : |(m : ℝ)| ≤ 2 ^ 20
  s_ok : s.Ok
  s_le : |s.val| ≤ 0.0026121
  l_near : l.Near c (0.41 / 2 ^ 105)
  c_le : |c| ≤ 0.4055
  zero : (l = ⟨0, 0⟩ ∧ c = 0) ∨ 0.0077 ≤ |c|

theorem LogInput.m_double {m : ℤ} {s l : DD ℝ} {c : ℝ} (h : LogInput m s l c) : IsDouble m := by
  have := h.m_le
  rw [← Int.cast_abs] at this
  have : |m| ≤ 2 ^ 20 := by exact_mod_cast this
  exact isDouble_int (this.trans (by norm_num))

set_option maxHeartbeats 1000000 in
/-- **The lean sum**: two exact high sums, the low parts and the tail in double. -/
theorem leanLogOf_err (b : Build) {m : ℤ} {s l : DD ℝ} {c : ℝ} (h : LogInput m s l c) :
    (b.leanLogOf m s l).Ok ∧ |(b.leanLogOf m s l).val - (m * log 2 + c + log ((1 + s.val) / (1 - s.val)))|
      ≤ 1.25e-7 * U + 14.5 * (U * U) * |(m : ℝ)| := by
  have dm := h.m_double
  obtain ⟨m₀, hs, hv, hl, hc, hz⟩ := h
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have hsl := Build.η_le_slack
  obtain ⟨dt, t₁, t₂, t₃⟩ := leanAtanh_err b hs hv
  have L := ddLn2_near b
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have la : |log 2| = log 2 := abs_of_pos (by linarith)
  have Lh : |b.ddLn2.hi| ≤ 0.69315 := (L.hi_le (V := 0.693148) (by rw [la]; linarith)).trans (by norm_num)
  have Lh' : 0.69314 ≤ |b.ddLn2.hi| := le_trans (by norm_num) (L.le_hi (L := 0.693147) (by rw [la]; linarith))
  have Ll : |b.ddLn2.lo| ≤ 0.69315 * U := by have := L.ok.small; rw [hU] at *; linarith
  have M := abs_nonneg (m : ℝ)
  have sh : |s.hi| ≤ 0.0026122 := by have := hs.hi_le; rw [hU] at this; linarith
  have sl : |s.lo| ≤ 0.0026122 * U := by have := hs.small; rw [hU] at *; linarith
  have lh : |l.hi| ≤ 0.40551 := (hl.hi_le hc).trans (by norm_num)
  have ll : |l.lo| ≤ 0.40551 * U := by have := hl.ok.small; rw [hU] at *; linarith
  have d2 : IsDouble (2 * s.hi) := by
    have := hs.hi.mul_zpow (k := 1) (by norm_num); rwa [zpow_one, mul_comm] at this
  unfold Machine.leanLogOf
  dsimp only
  set t := 2 * b.rnd (b.rnd (s.hi * b.rnd (s.hi * s.hi)) * b.horner b.atanhCoef (b.rnd (s.hi * s.hi)) 3 1)
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := b.twoProd_spec dm L.ok.hi
  have mL := abs_mul_le (le_refl |(m : ℝ)|) Lh
  have mL' : |(m : ℝ)| * 0.69314 ≤ |(m : ℝ) * b.ddLn2.hi| := by rw [abs_mul]; gcongr
  set a := b.twoProd (m : ℝ) b.ddLn2.hi with ha
  have a₆ := abs_sub_abs_le_abs_sub a.hi (m * b.ddLn2.hi)
  have a₇ := abs_sub_abs_le_abs_sub (m * b.ddLn2.hi) a.hi
  rw [abs_sub_comm] at a₇
  have a₈ : |a.hi| ≤ 0.6932 * |(m : ℝ)| + η := by rw [hU] at *; linarith
  have a₉ : 0.6931 * |(m : ℝ)| - η ≤ |a.hi| := by rw [hU] at *; linarith
  have zero : m = 0 → a = ⟨0, 0⟩ := fun e => by rw [ha, e]; simp [Machine.twoProd, b.rnd_zero]
  have one : m ≠ 0 → (1 : ℝ) ≤ |(m : ℝ)| := fun e => by exact_mod_cast Int.one_le_abs e
  have ηs : η ≤ 1e-20 := by rw [hU] at hη'; linarith
  -- the high sums
  have k₁ : Leads a.hi l.hi := by
    by_cases e : m = 0
    · exact .inr (.inl (by rw [zero e]))
    · have := one e; exact .inl (by linarith)
  obtain ⟨p₁, p₂, p₃⟩ := b.fastTwoSum_spec a₁ hl.ok.hi k₁
  have p₄ := (b.sum_err a₁ hl.ok.hi).1
  rw [← p₃] at p₄
  set p := b.fastTwoSum a.hi l.hi
  have p₅ := abs_add_le a.hi l.hi
  have p₆ := abs_sub_abs_le_abs_sub p.hi (a.hi + l.hi)
  have p₇ := abs_sub_abs_le_abs_sub (a.hi + l.hi) p.hi
  rw [abs_sub_comm] at p₇
  have p₈ := p₁.small
  -- where m or ln c is not 0, the sum is past 2s
  have far : (m ≠ 0 ∨ 0.0077 ≤ |c|) → 0.00769 ≤ |p.hi| := fun hh => by
    by_cases e : m = 0
    · have q : 0.0077 ≤ |c| := hh.resolve_left (by simpa using e)
      have q' := hl.le_hi q
      have : a.hi = 0 := by rw [zero e]
      rw [this, zero_add] at p₇ p₄
      norm_num at q'
      rw [hU] at p₄; linarith
    · have := one e
      have : |a.hi| ≤ |a.hi + l.hi| + |l.hi| := by
        calc |a.hi| = |(a.hi + l.hi) - l.hi| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      rw [hU] at p₄; linarith
  have k₂ : Leads p.hi (2 * s.hi) := by
    by_cases hh : m ≠ 0 ∨ 0.0077 ≤ |c|
    · have := far hh
      refine .inl ?_
      rw [abs_mul, abs_two]; linarith
    · rw [not_or, not_not] at hh
      obtain ⟨e₁, e₂⟩ := hh
      obtain ⟨e₃, -⟩ := hz.resolve_right e₂
      refine .inr (.inl ?_)
      rw [p₃, zero e₁, e₃, add_zero, b.rnd_zero]
  obtain ⟨q₁, q₂, q₃⟩ := b.fastTwoSum_spec p₁.hi d2 k₂
  have q₄ := (b.sum_err p₁.hi d2).1
  rw [← q₃] at q₄
  set q := b.fastTwoSum p.hi (2 * s.hi)
  have q₅ := abs_add_le p.hi (2 * s.hi)
  have q₆ := abs_sub_abs_le_abs_sub q.hi (p.hi + 2 * s.hi)
  have q₇ := abs_sub_abs_le_abs_sub (p.hi + 2 * s.hi) q.hi
  rw [abs_sub_comm] at q₇
  have q₈ := q₁.small
  have s2 : |2 * s.hi| = 2 * |s.hi| := by rw [abs_mul, abs_two]
  -- the low parts
  have b₁ : |p.lo| ≤ U * (0.6933 * |(m : ℝ)| + 0.4056) := by rw [hU] at *; linarith
  have b₂ : |q.lo| ≤ U * (0.6934 * |(m : ℝ)| + 0.4109) := by rw [hU] at *; linarith
  obtain ⟨c₁, e₁⟩ := step_err b b₁ b₂
  set r₁ := b.rnd (p.lo + q.lo)
  have b₃ : |a.lo| ≤ U * (0.69316 * |(m : ℝ)|) + 2 * η := by rw [hU] at *; linarith
  have mLl := abs_mul_le (le_refl |(m : ℝ)|) Ll
  have g₁ := b.prod_err 40 (m : ℝ) b.ddLn2.lo
  have g₂ := abs_sub_abs_le_abs_sub (b.prod 40 (m : ℝ) b.ddLn2.lo) (m * b.ddLn2.lo)
  have b₄ : |b.prod 40 (m : ℝ) b.ddLn2.lo| ≤ U * (0.69316 * |(m : ℝ)|) + η := by rw [hU] at *; linarith
  obtain ⟨c₂, e₂⟩ := step_err b b₃ b₄
  set r₂ := b.rnd (a.lo + b.prod 40 (m : ℝ) b.ddLn2.lo)
  obtain ⟨c₃, e₃⟩ := step_err b e₁ e₂
  set r₃ := b.rnd (r₁ + r₂)
  have b₅ : |2 * s.lo| ≤ 0.0052244 * U := by rw [abs_mul, abs_two]; linarith
  obtain ⟨c₄, e₄⟩ := step_err b ll b₅
  set r₄ := b.rnd (l.lo + 2 * s.lo)
  obtain ⟨c₅, e₅⟩ := step_err b e₃ e₄
  set r₅ := b.rnd (r₃ + r₄)
  obtain ⟨c₆, e₆⟩ := step_err b e₅ t₃
  have k₃ : Leads q.hi (b.rnd (r₅ + t)) := by
    by_cases hh : m ≠ 0 ∨ 0.0077 ≤ |c|
    · have := far hh
      have : |p.hi| ≤ |p.hi + 2 * s.hi| + |2 * s.hi| := by
        calc |p.hi| = |(p.hi + 2 * s.hi) - 2 * s.hi| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      refine .inl (e₆.trans ?_)
      rw [hU] at *; linarith
    · -- only 2s is left
      rw [not_or, not_not] at hh
      obtain ⟨f₁, f₂⟩ := hh
      obtain ⟨f₃, -⟩ := hz.resolve_right f₂
      have ph : p.hi = 0 := by rw [p₃, zero f₁, f₃, add_zero, b.rnd_zero]
      have pl : p.lo = 0 := by rw [ph, abs_zero, mul_zero] at p₈; exact abs_nonpos_iff.1 p₈
      have qh : q.hi = 2 * s.hi := by rw [q₃, ph, zero_add, b.rnd_eq d2]
      have ql : q.lo = 0 := by unfold DD.val at q₂; rw [ph, qh] at q₂; linarith
      have al : a.lo = 0 := by rw [zero f₁]
      have g₀ : b.prod 40 (m : ℝ) b.ddLn2.lo = 0 := by
        rw [f₁]; unfold Machine.prod; simp [b.rnd_zero]
      have h₁ : r₁ = 0 := by change b.rnd (p.lo + q.lo) = 0; rw [pl, ql, add_zero, b.rnd_zero]
      have h₂ : r₂ = 0 := by change b.rnd (a.lo + b.prod 40 (m : ℝ) b.ddLn2.lo) = 0; rw [al, g₀, add_zero, b.rnd_zero]
      have h₃ : r₃ = 0 := by change b.rnd (r₁ + r₂) = 0; rw [h₁, h₂, add_zero, b.rnd_zero]
      have llz : |l.lo| ≤ 0 := by rw [f₃]; simp
      have h₄ := (step_err b llz (le_refl |2 * s.lo|)).2
      have h₅ := (step_err b (x := r₃) (X := 0) (by rw [h₃]; simp) h₄).2
      have h₆ := (step_err b h₅ t₂).2
      refine Build.leads_of (h₆.trans ?_)
      rw [qh, abs_mul, abs_mul, abs_two]
      have := hs.small
      rw [hU] at *
      linarith [abs_nonneg s.hi]
  obtain ⟨o₁, o₂⟩ := b.fastTwoSum_rnd q₁.hi k₃
  refine ⟨o₁, ?_⟩
  rw [o₂]
  have mE := abs_mul_le (le_refl |(m : ℝ)|) L.err
  have lE := hl.err
  have split : q.hi + b.rnd (r₅ + t) - (m * log 2 + c + log ((1 + s.val) / (1 - s.val)))
      = (b.rnd (r₅ + t) - (r₅ + t)) + (r₅ - (r₃ + r₄)) + (r₃ - (r₁ + r₂)) + (r₁ - (p.lo + q.lo))
        + (r₂ - (a.lo + b.prod 40 (m : ℝ) b.ddLn2.lo)) + (b.prod 40 (m : ℝ) b.ddLn2.lo - m * b.ddLn2.lo)
        + (r₄ - (l.lo + 2 * s.lo)) + (a.val - m * b.ddLn2.hi) + m * (b.ddLn2.val - log 2) + (l.val - c)
        + (t - (log ((1 + s.val) / (1 - s.val)) - 2 * s.val)) := by
    unfold DD.val at *; linear_combination p₂ + q₂
  rw [split]
  have tri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y₁ y₂ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + y₁ + y₂|
      ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| + |x₉| + |y₁| + |y₂| := fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y₁ y₂ => by
    rw [abs_le]
    constructor <;> linarith [le_abs_self x₁, le_abs_self x₂, le_abs_self x₃, le_abs_self x₄, le_abs_self x₅, le_abs_self x₆,
      le_abs_self x₇, le_abs_self x₈, le_abs_self x₉, le_abs_self y₁, le_abs_self y₂, neg_le_abs x₁, neg_le_abs x₂,
      neg_le_abs x₃, neg_le_abs x₄, neg_le_abs x₅, neg_le_abs x₆, neg_le_abs x₇, neg_le_abs x₈, neg_le_abs x₉,
      neg_le_abs y₁, neg_le_abs y₂]
  refine (tri _ _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [hU] at *
  linarith only [c₁, c₂, c₃, c₄, c₅, c₆, g₁, mLl, a₃, mE, lE, t₁, hη, hη', M]

/-! ## The full kernel -/

theorem fullAtanh_err (b : Build) {s : DD ℝ} (hs : s.Ok) (hv : |s.val| ≤ 0.0026121) :
    (b.fullAtanh s).Near (log ((1 + s.val) / (1 - s.val)) / 2) (0.035 / 2 ^ 106) := by
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have hη'' := Build.η_le_U
  have hsl := Build.η_le_slack
  have v₂ : |s.val ^ 2| ≤ 6.82307e-6 := by
    rw [abs_pow]; calc _ ≤ (0.0026121 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have s₀ : s.Near s.val 0 := ⟨hs, by simp⟩
  have hz : (b.ddSqr s).Near (s.val ^ 2) (4.12e-5 / 2 ^ 106) := s₀.sqr b hv (by norm_num)
  have zh := hz.hi_near v₂
  have zh' : |(b.ddSqr s).hi| ≤ 6.8231e-6 := (hz.hi_le v₂).trans (by norm_num)
  obtain ⟨-, g₁, g₂⟩ := atanhTail_err b (z := s.val ^ 2) (z' := (b.ddSqr s).hi) (by rw [sLog_val]; linarith)
    (zh.trans (by rw [sLog_val]; push_cast; rw [u_cast, hU]; norm_num))
  unfold Machine.fullAtanh
  dsimp only
  set z := b.ddSqr s
  set g := b.horner b.atanhCoef z.hi 3 3
  set G := polyFrom (fun k => ((atanhA k : ℚ) : ℝ)) (s.val ^ 2) 3 3 with hG
  have w : |b.rnd (z.hi * g) - s.val ^ 2 * G| ≤ 4.01e-6 / 2 ^ 53 := by
    have e₁ := b.rnd_err (z.hi * g)
    have g₃ : |g| ≤ 0.142861 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
    have m₁ := abs_mul_le zh' g₃
    have m₂ := abs_mul_le zh g₁
    have m₃ := abs_mul_le zh' g₂
    have split : b.rnd (z.hi * g) - s.val ^ 2 * G = (b.rnd (z.hi * g) - z.hi * g) + z.hi * (g - G) + (z.hi - s.val ^ 2) * G := by
      ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [hU] at *; norm_num at *; linarith
  have i₁ : (b.ddInv 5).Near (1 / 5) (0.2001 / 2 ^ 105) := by
    have := ddInv_near b (n := 5) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have i₂ : (b.ddInv 3).Near (1 / 3) (0.3334 / 2 ^ 105) := by
    have := ddInv_near b (n := 3) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have u₁ := abs_mul_le v₂ g₁
  have s₁ := i₁.addBigOne b (b.rnd_double _) w (L := 0.2) (V := 0.2) (W := 9.8e-7) (E := 4.0101e-6 / 2 ^ 53)
    (by norm_num) (by norm_num) (u₁.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₁ := b.ddAddBigOne (b.ddInv 5) (b.rnd (z.hi * g))
  have a₁ : |1 / 5 + s.val ^ 2 * G| ≤ 0.200001 := (abs_add_le _ _).trans (by norm_num at u₁ ⊢; linarith)
  have s₂ := hz.mul b s₁ (E := 2.737e-11 / 2 ^ 53) v₂ a₁ (by norm_num)
  have a₂ := abs_mul_le v₂ a₁
  have s₃ := i₂.addBig b s₂ (L := 0.3333) (V := 0.3334) (W := 1.4e-6) (E := 2.74e-11 / 2 ^ 53)
    (by norm_num) (by norm_num) (a₂.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₃ := b.ddAddBig (b.ddInv 3) (b.ddMul z p₁)
  have a₃ : |1 / 3 + s.val ^ 2 * (1 / 5 + s.val ^ 2 * G)| ≤ 0.33334 := (abs_add_le _ _).trans (by norm_num at a₂ ⊢; linarith)
  have t₁ := s₀.mul b hz (E := 2.6e-7 / 2 ^ 106) hv v₂ (by norm_num)
  have t₂ := t₁.mul b s₃ (E := 0.0045 / 2 ^ 106) (abs_mul_le hv v₂) a₃ (by norm_num)
  set y₁ := b.ddMul s z
  set y₂ := b.ddMul y₁ p₃
  have H := abs_nonneg s.hi
  have hp : |s.hi| ≤ 0.0026122 := by have := hs.hi_le; rw [hU] at this; linarith
  have y₃ : |y₂.hi| ≤ 1e-5 * |s.hi| + 20 * η := by
    have k₁ := (ddMul_hi b hs hz.ok).1
    have k₂ := (ddMul_hi b t₁.ok s₃.ok).1
    have k₃ : |p₃.hi| ≤ 0.33335 := (s₃.hi_le a₃).trans (by norm_num)
    have k₄ : |s.hi| * |z.hi| ≤ |s.hi| * 6.8231e-6 := by gcongr
    have k₅ : |y₁.hi| * |p₃.hi| ≤ |y₁.hi| * 0.33335 := by gcongr
    linarith
  obtain ⟨o₁, o₂⟩ := b.ddAddBig_err hs t₂.ok (Build.leads_of (by linarith)) (by
    have : |s.hi| ≤ |s.hi + y₂.hi| + |y₂.hi| := by
      calc |s.hi| = |(s.hi + y₂.hi) - y₂.hi| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith)
  refine ⟨o₁, ?_⟩
  have S : s.val + s.val * s.val ^ 2 * (1 / 3 + s.val ^ 2 * (1 / 5 + s.val ^ 2 * G)) = atanhSum 6 s.val := by
    rw [hG, polyFrom_eq]
    norm_num [atanhSum, Finset.sum_range_succ, atanhA]; ring
  have t₃ := log_sub_atanhSum 6 (x := s.val) (by linarith)
  have t₄ : 2 * |s.val| ^ (2 * 6 + 1) / (1 - |s.val|) ≤ 0.043 / 2 ^ 106 := by
    calc _ ≤ 2 * (0.0026121 : ℝ) ^ (2 * 6 + 1) / (1 - 0.0026121) := by gcongr
      _ ≤ _ := by norm_num
  have split : (b.ddAddBig s y₂).val - log ((1 + s.val) / (1 - s.val)) / 2 = ((b.ddAddBig s y₂).val - (s.val + y₂.val))
      + (y₂.val - s.val * s.val ^ 2 * (1 / 3 + s.val ^ 2 * (1 / 5 + s.val ^ 2 * G)))
      - 1 / 2 * (log ((1 + s.val) / (1 - s.val)) - 2 * atanhSum 6 s.val) := by rw [← S]; ring
  rw [split]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e := t₂.err
  rw [UU_val] at o₂
  norm_num at *; linarith

/-- **The full sum**: every step in double-double. -/
theorem fullLogOf_err (b : Build) {m : ℤ} {s l : DD ℝ} {c : ℝ} (h : LogInput m s l c) :
    (b.fullLogOf m s l).Ok ∧ |(b.fullLogOf m s l).val - (m * log 2 + c + log ((1 + s.val) / (1 - s.val)))|
      ≤ 3.5 / 2 ^ 106 + 7.8 / 2 ^ 106 * |(m : ℝ)| := by
  have dm := h.m_double
  obtain ⟨m₀, hs, hv, hl, hc, hz⟩ := h
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have hsl := Build.η_le_slack
  have A := fullAtanh_err b hs hv
  have L := ddLn2_near b
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have la : |log 2| = log 2 := abs_of_pos (by linarith)
  have Lh : |b.ddLn2.hi| ≤ 0.69315 := (L.hi_le (V := 0.693148) (by rw [la]; linarith)).trans (by norm_num)
  have M := abs_nonneg (m : ℝ)
  have lh : |l.hi| ≤ 0.40551 := (hl.hi_le hc).trans (by norm_num)
  have one : m ≠ 0 → (1 : ℝ) ≤ |(m : ℝ)| := fun e => by exact_mod_cast Int.one_le_abs e
  unfold Machine.fullLogOf
  dsimp only
  set p := b.fullAtanh s
  -- 2·atanh s
  have A₂ : (⟨2 * p.hi, 2 * p.lo⟩ : DD ℝ).Ok ∧ (⟨2 * p.hi, 2 * p.lo⟩ : DD ℝ).val = 2 * p.val := by
    have twice : ∀ {x : ℝ}, IsDouble x → IsDouble (2 * x) := fun hx => by
      have := hx.mul_zpow (k := 1) (by norm_num); rwa [zpow_one, mul_comm] at this
    refine ⟨⟨twice A.ok.hi, twice A.ok.lo, ?_⟩, by unfold DD.val; ring⟩
    have := A.ok.small
    change |2 * p.lo| ≤ U * |2 * p.hi|
    rw [abs_mul, abs_mul, abs_two]; linarith
  have atanh_le : |log ((1 + s.val) / (1 - s.val)) / 2| ≤ 0.0026122 := by
    have t₃ := log_sub_atanhSum 1 (x := s.val) (by linarith)
    have t₄ : 2 * |s.val| ^ (2 * 1 + 1) / (1 - |s.val|) ≤ 1e-7 := by
      calc _ ≤ 2 * (0.0026121 : ℝ) ^ (2 * 1 + 1) / (1 - 0.0026121) := by gcongr
        _ ≤ _ := by norm_num
    have t₅ : atanhSum 1 s.val = s.val := by norm_num [atanhSum]
    rw [t₅] at t₃
    have := abs_sub_abs_le_abs_sub (log ((1 + s.val) / (1 - s.val))) (2 * s.val)
    rw [abs_mul, abs_two] at this
    rw [abs_div, abs_two]; linarith
  have ph : |2 * p.hi| ≤ 0.00523 := by
    rw [abs_mul, abs_two]
    have : |p.hi| ≤ 0.002613 := (A.hi_le atanh_le).trans (by norm_num)
    linarith
  -- m·ln 2
  obtain ⟨a₁, a₂⟩ := b.ddMulOne_err L.ok dm
  set a := b.ddMulOne b.ddLn2 (m : ℝ)
  have mE := abs_mul_le L.err (le_refl |(m : ℝ)|)
  have Lm : |b.ddLn2.hi| * |(m : ℝ)| ≤ 0.69315 * |(m : ℝ)| := by gcongr
  rw [UU_val] at a₂
  have a₃ : |a.val - m * log 2| ≤ 3.51 / 2 ^ 106 * |(m : ℝ)| + 4 * η := by
    calc _ = |(a.val - b.ddLn2.val * m) + (b.ddLn2.val - log 2) * m| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have mL : |(m : ℝ) * log 2| = |(m : ℝ)| * log 2 := by rw [abs_mul, la]
  have mL₁ : |(m : ℝ)| * log 2 ≤ 0.6931472 * |(m : ℝ)| := by rw [mul_comm]; gcongr; linarith
  have mL₂ : 0.6931471 * |(m : ℝ)| ≤ |(m : ℝ)| * log 2 := by rw [mul_comm |(m : ℝ)|]; gcongr; linarith
  have a₄ := abs_sub_abs_le_abs_sub a.val (m * log 2)
  have a₅ := abs_sub_abs_le_abs_sub (m * log 2) a.val
  rw [abs_sub_comm] at a₅
  rw [mL] at a₄ a₅
  have a₆ := a₁.hi_le
  have a₇ := a₁.val_le
  rw [hU] at a₆ a₇
  have a₈ : |a.hi| ≤ 0.6932 * |(m : ℝ)| + 5 * η := by linarith [abs_nonneg a.val]
  have a₉ : 0.6931 * |(m : ℝ)| - 5 * η ≤ |a.hi| := by linarith [abs_nonneg a.hi]
  have ηs : η ≤ 1e-20 := by norm_num at hη' ⊢; linarith
  have zero : m = 0 → |a.hi| ≤ 5 * η := fun e => by rw [e] at a₈; simpa using a₈
  -- with ln c
  have h₁ : |a.hi| ≤ |a.hi + l.hi| + |l.hi| := by
    calc |a.hi| = |(a.hi + l.hi) - l.hi| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have h₂ : |l.hi| ≤ |a.hi + l.hi| + |a.hi| := by
    calc |l.hi| = |(a.hi + l.hi) - a.hi| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  obtain ⟨t₁, t₂⟩ := b.ddAdd_err a₁ hl.ok (by
    by_cases e : m = 0
    · have := zero e; linarith [abs_nonneg (a.hi + l.hi)]
    · have := one e; linarith)
  set t := b.ddAdd a l
  rw [UU_val] at t₂
  have v₁ : t.val = a.hi + l.hi + (a.lo + l.lo) + (t.val - (a.val + l.val)) := by unfold DD.val; ring
  have al := a₁.small
  have ll := hl.ok.small
  rw [hU] at al ll
  have t₃ : |t.val| ≤ |a.hi + l.hi| + (|a.lo| + |l.lo|) + |t.val - (a.val + l.val)| := by
    conv_lhs => rw [v₁]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))) le_rfl)
  have t₄ : |a.hi + l.hi| ≤ |t.val| + (|a.lo| + |l.lo|) + |t.val - (a.val + l.val)| := by
    have : a.hi + l.hi = t.val - (a.lo + l.lo) - (t.val - (a.val + l.val)) := by unfold DD.val; ring
    calc _ = |t.val - (a.lo + l.lo) - (t.val - (a.val + l.val))| := by rw [← this]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))) le_rfl)
  have t₅ := t₁.hi_le
  have t₆ := t₁.val_le
  rw [hU] at t₅ t₆
  have t₇ : |t.hi| ≤ 0.6933 * |(m : ℝ)| + 0.4057 := by
    have := abs_add_le a.hi l.hi
    linarith [abs_nonneg t.val]
  have last : |t.hi| + |2 * p.hi| ≤ 1000 * |t.hi + 2 * p.hi| + Build.slack := by
    have h₃ : |t.hi| ≤ |t.hi + 2 * p.hi| + |2 * p.hi| := by
      calc |t.hi| = |(t.hi + 2 * p.hi) - 2 * p.hi| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have h₄ : |2 * p.hi| ≤ |t.hi + 2 * p.hi| + |t.hi| := by
      calc |2 * p.hi| = |(t.hi + 2 * p.hi) - t.hi| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    by_cases e : m = 0
    · have hz' := zero e
      rcases hz with ⟨e₁, -⟩ | h
      · have e₂ : l.hi = 0 := by rw [e₁]
        have e₃ : l.lo = 0 := by rw [e₁]
        rw [e₂, abs_zero, add_zero] at t₂
        rw [e₂, e₃, add_zero, abs_zero] at t₃
        linarith [abs_nonneg t.val, abs_nonneg (t.hi + 2 * p.hi)]
      · have := hl.le_hi h
        norm_num at this
        linarith [abs_nonneg t.hi, abs_nonneg (a.hi + l.hi)]
    · have := one e
      linarith [abs_nonneg t.hi]
  obtain ⟨o₁, o₂⟩ := b.ddAdd_err t₁ A₂.1 last
  rw [A₂.2, UU_val] at o₂
  refine ⟨o₁, ?_⟩
  set o := b.ddAdd t ⟨2 * p.hi, 2 * p.lo⟩
  have lE := hl.err
  have pE := A.err
  have split : o.val - (m * log 2 + c + log ((1 + s.val) / (1 - s.val))) = (o.val - (t.val + 2 * p.val))
      + (t.val - (a.val + l.val)) + (a.val - m * log 2) + (l.val - c) + 2 * (p.val - log ((1 + s.val) / (1 - s.val)) / 2) := by
    ring
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
  rw [abs_mul, abs_two]
  change |o.val - (t.val + 2 * p.val)| ≤ 3.01 * (1 / 2 ^ 106) * (|t.hi| + |2 * p.hi|) at o₂
  linarith only [o₂, t₂, a₃, lE, pE, t₇, ph, a₈, lh, hη', hη, M, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1e-6 / 2 ^ 106)]

/-! ## ln x -/

/-- From the kernels' sums to ln x, and from |m| to the result. -/
theorem logOf_shift {v m c φ σ x E P h : ℝ} (hφ : 0.7499 ≤ φ) (hφ' : φ ≤ 1.5001) (hc : 0.75 ≤ c)
    (hσ : |(φ - c) / (φ + c)| ≤ 0.002612) {g : ℝ} (g₁ : g ≤ 7) (hs : |σ - (φ - c) / (φ + c)| ≤ g / 2 ^ 106)
    (hx : log x = m * log 2 + log φ) (hv : |v - (m * log 2 + log c + log ((1 + σ) / (1 - σ)))| ≤ E + P / 2 ^ 106 * |m|)
    (hh : |h - v| ≤ 2 * U * |v|) (E₁ : E ≤ 1e-20) (P₀ : 0 ≤ P) (P₁ : P ≤ 20) :
    |v - log x| ≤ E + (2.012 * g + 0.001 + 0.59 * P) / 2 ^ 106 + 1.444 * P / 2 ^ 106 * |h| := by
  have hU := U_val
  set τ := (φ - c) / (φ + c) with hτ
  have S : 0 < φ + c := by linarith
  obtain ⟨σ₁, σ₂⟩ := abs_le.1 hσ
  have hs' : |σ - τ| ≤ 7 / 2 ^ 106 := hs.trans (by gcongr)
  obtain ⟨σ₃, σ₄⟩ := abs_le.1 hs'
  norm_num at σ₃ σ₄
  have d₁ : 0 < 1 - σ := by linarith
  have d₂ : 0 < 1 + τ := by linarith
  have d₃ : 0 < 1 - τ := by linarith
  have d₄ : 0 < 1 + σ := by linarith
  have ratio : (1 + τ) / (1 - τ) = φ / c := by
    have h₁ : 1 + τ = 2 * φ / (φ + c) := by rw [hτ]; field_simp; ring
    have h₂ : 1 - τ = 2 * c / (φ + c) := by rw [hτ]; field_simp; ring
    rw [h₁, h₂]; field_simp
  have logs : log φ = log c + log ((1 + τ) / (1 - τ)) := by
    rw [ratio, log_div (by linarith) (by linarith)]; ring
  -- the quotient's error moves the logarithm by twice as much
  have move : |log ((1 + σ) / (1 - σ)) - log ((1 + τ) / (1 - τ))| ≤ 2.012 * (g / 2 ^ 106) := by
    have e : (1 + σ) / (1 - σ) / ((1 + τ) / (1 - τ)) = 1 + 2 * (σ - τ) / ((1 - σ) * (1 + τ)) := by field_simp; ring
    rw [← log_div (by positivity) (by positivity), e]
    have D : 0.99 ≤ (1 - σ) * (1 + τ) := by nlinarith
    have small : |2 * (σ - τ) / ((1 - σ) * (1 + τ))| ≤ 2.0065 * (g / 2 ^ 106) := by
      have D' : 0.997 ≤ (1 - σ) * (1 + τ) := by nlinarith
      rw [abs_div, abs_of_pos (by linarith : 0 < (1 - σ) * (1 + τ)), div_le_iff₀ (by linarith), abs_mul, abs_two]
      nlinarith [abs_nonneg (σ - τ)]
    have top : g / 2 ^ 106 ≤ 7 / 2 ^ 106 := by gcongr
    have g₀ : 0 ≤ g / 2 ^ 106 := (abs_nonneg _).trans hs
    refine (abs_log_le (small.trans (le_trans (by gcongr) (by norm_num : 2.0065 * ((7 : ℝ) / 2 ^ 106) ≤ _)))).trans ?_
    linarith
  have near : |v - log x| ≤ E + P / 2 ^ 106 * |m| + 2.012 * (g / 2 ^ 106) := by
    rw [hx, logs]
    calc _ = |(v - (m * log 2 + log c + log ((1 + σ) / (1 - σ)))) + (log ((1 + σ) / (1 - σ)) - log ((1 + τ) / (1 - τ)))| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add hv move
  -- |m| from the result
  have l₁ := log_two_gt_d9
  have φl : |log φ| ≤ 0.4056 := by
    have h₁ : log φ ≤ 0.4056 := by
      have : log φ ≤ log (1.5 * 1.00007) := log_le_log (by linarith) (by linarith)
      rw [log_mul (by norm_num) (by norm_num)] at this
      have := log_three_halves
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.00007)
      linarith
    have h₂ : -0.4056 ≤ log φ := by
      have : log (1.5 : ℝ)⁻¹ ≤ log φ := log_le_log (by norm_num) (by norm_num; linarith)
      rw [log_inv] at this
      have := log_three_halves
      linarith
    exact abs_le.2 ⟨h₂, h₁⟩
  have M := abs_nonneg m
  have mb : |m| * log 2 ≤ |log x| + 0.4056 := by
    have : |m * log 2| ≤ |log x| + |log φ| := by
      calc _ = |log x - log φ| := by rw [hx]; congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_pos (by linarith : 0 < log 2)] at this
    linarith
  have m₁ : 0.6931471 * |m| ≤ |m| * log 2 := by rw [mul_comm]; gcongr; linarith
  have x₁ : |log x| ≤ |v| + |v - log x| := by
    calc _ = |v - (v - log x)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have v₁ : |v| ≤ |h| + |h - v| := by
    calc _ = |h - (h - v)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  rw [hU] at hh
  have Pm : P / 2 ^ 106 * |m| ≤ 1e-30 * |m| := by
    gcongr; rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have top : g / 2 ^ 106 ≤ 7 / 2 ^ 106 := by gcongr
  have m₂ : |m| ≤ 1.4428 * |h| + 0.5853 := by
    generalize g / (2 : ℝ) ^ 106 = G at *
    norm_num at top; linarith [abs_nonneg v]
  have H := abs_nonneg h
  have Q : 0 ≤ P / 2 ^ 106 := by positivity
  have : P / 2 ^ 106 * |m| ≤ P / 2 ^ 106 * (1.4428 * |h| + 0.5853) := by gcongr
  have e₁ : 1.444 * P / 2 ^ 106 * |h| = 1.444 * (P / 2 ^ 106 * |h|) := by ring
  have e₂ : (2.012 * g + 0.001 + 0.59 * P) / 2 ^ 106 = 2.012 * (g / 2 ^ 106) + 0.001 / 2 ^ 106 + 0.59 * (P / 2 ^ 106) := by ring
  have e₃ : 0 ≤ P / 2 ^ 106 * |h| := by positivity
  rw [e₁, e₂]
  generalize P / (2 : ℝ) ^ 106 * |h| = R at *
  linarith

/-- The kernels' operands for x, and ln x from them. -/
theorem logInput_of (b : Build) {x : DD ℝ} (hx : x.Ok) (h₁ : 1 / 2 ^ 100 ≤ x.hi) (h₂ : x.hi ≤ 2 ^ 100) :
    LogInput (Machine.logScale x.hi) (b.ddLogRest x) (b.logTable (b.logPoint x.hi).toNat) (log ((b.logPoint x.hi : ℝ) / 128))
      ∧ log x.val = Machine.logScale x.hi * log 2 + log (x.val / 2 ^ Machine.logScale x.hi) := by
  have x₀ : 0 < x.hi := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨f₁, f₂, j₁, j₂, -⟩ := logScale_spec b x₀
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := logRest_err b hx x₀
  set m := Machine.logScale x.hi with hm
  have P : (0 : ℝ) < 2 ^ m := by positivity
  set j := (b.logPoint x.hi).toNat with hj
  have jz : ((b.logPoint x.hi : ℤ) : ℝ) = (j : ℝ) := by
    rw [hj]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  obtain ⟨t₁, t₂, t₃⟩ := logTable_near b (j := j) (by omega) (by omega)
  have mr : -101 ≤ m ∧ m ≤ 101 := by
    have a₁ : x.hi < 2 * 2 ^ m := by rw [div_lt_iff₀ P] at f₂; linarith
    have a₂ : 1 / 2 * 2 ^ m < x.hi := by rw [le_div_iff₀ P] at f₁; linarith
    constructor
    · by_contra hc
      have : (2 : ℝ) ^ m ≤ 2 ^ (-102 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this h₁; linarith
    · by_contra hc
      have : (2 : ℝ) ^ (102 : ℤ) ≤ 2 ^ m := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this h₂; linarith
  rw [jz]
  refine ⟨⟨?_, r₁, ?_, t₁, t₂, t₃.imp (fun h => ⟨h.1, ?_⟩) id⟩, ?_⟩
  · have : |m| ≤ 101 := abs_le.2 mr
    rw [← Int.cast_abs]
    exact le_trans (by exact_mod_cast this : ((|m| : ℤ) : ℝ) ≤ 101) (by norm_num)
  · have := abs_sub_abs_le_abs_sub (b.ddLogRest x).val ((x.val / 2 ^ m - (b.logPoint x.hi : ℝ) / 128)
      / (x.val / 2 ^ m + (b.logPoint x.hi : ℝ) / 128))
    norm_num at r₅ this r₄ ⊢; linarith
  · rw [h.2]; norm_num
  · have φ₀ : 0 < x.val / 2 ^ m := by linarith
    rw [← log_zpow, ← log_mul P.ne' φ₀.ne']
    congr 1; field_simp

/-- **The lean kernel** for 2^-100 ≤ x ≤ 2^100, in every build. -/
theorem leanLog_err (b : Build) {x : DD ℝ} (hx : x.Ok) (h₁ : 1 / 2 ^ 100 ≤ x.hi) (h₂ : x.hi ≤ 2 ^ 100) :
    (b.leanLog x).Ok ∧ |(b.leanLog x).val - log x.val| ≤ 1.26e-7 * U + 21 / 2 ^ 106 * |(b.leanLog x).hi| := by
  obtain ⟨i, e⟩ := logInput_of b hx h₁ h₂
  have x₀ : 0 < x.hi := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨-, -, j₁, -, -⟩ := logScale_spec b x₀
  obtain ⟨-, r₂, r₃, r₄, r₅⟩ := logRest_err b hx x₀
  obtain ⟨o₁, o₂⟩ := leanLogOf_err b i
  refine ⟨o₁, ?_⟩
  have c₁ : (0.75 : ℝ) ≤ (b.logPoint x.hi : ℝ) / 128 := by
    have : (96 : ℝ) ≤ (b.logPoint x.hi : ℤ) := by exact_mod_cast j₁
    linarith
  have hi := o₁.hi_near
  have U₀ := U_pos
  rw [UU_val] at o₂
  refine (logOf_shift (E := 1.25e-7 * U) (P := 14.5) r₂ r₃ c₁ r₄ (g := 0.07) (by norm_num) r₅ e
    (by rw [show (14.5 : ℝ) / 2 ^ 106 = 14.5 * (1 / 2 ^ 106) by ring]; exact o₂)
    (hi.trans (by gcongr; linarith)) (by rw [U_val]; norm_num) (by norm_num) (by norm_num)).trans ?_
  change _ ≤ _ + _ * |(b.leanLogOf _ _ _).hi|
  have H := abs_nonneg (b.leanLogOf (Machine.logScale x.hi) (b.ddLogRest x) (b.logTable (b.logPoint x.hi).toNat)).hi
  rw [U_val]; linarith

/-- **The full kernel** for 2^-100 ≤ x ≤ 2^100, in every build. -/
theorem fullLog_err (b : Build) {x : DD ℝ} (hx : x.Ok) (h₁ : 1 / 2 ^ 100 ≤ x.hi) (h₂ : x.hi ≤ 2 ^ 100) :
    (b.fullLog x).Ok ∧ |(b.fullLog x).val - log x.val| ≤ 8.3 / 2 ^ 106 + 11.3 / 2 ^ 106 * |(b.fullLog x).hi| := by
  obtain ⟨i, e⟩ := logInput_of b hx h₁ h₂
  have x₀ : 0 < x.hi := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨-, -, j₁, -, -⟩ := logScale_spec b x₀
  obtain ⟨-, r₂, r₃, r₄, r₅⟩ := logRest_err b hx x₀
  obtain ⟨o₁, o₂⟩ := fullLogOf_err b i
  refine ⟨o₁, ?_⟩
  have c₁ : (0.75 : ℝ) ≤ (b.logPoint x.hi : ℝ) / 128 := by
    have : (96 : ℝ) ≤ (b.logPoint x.hi : ℤ) := by exact_mod_cast j₁
    linarith
  have hi := o₁.hi_near
  have U₀ := U_pos
  refine (logOf_shift (E := 3.5 / 2 ^ 106) (P := 7.8) r₂ r₃ c₁ r₄ (g := 0.07) (by norm_num) r₅ e o₂
    (hi.trans (by gcongr; linarith)) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  change _ ≤ _ + _ * |(b.fullLogOf _ _ _).hi|
  have H := abs_nonneg (b.fullLogOf (Machine.logScale x.hi) (b.ddLogRest x) (b.logTable (b.logPoint x.hi).toNat)).hi
  linarith

end Libq
