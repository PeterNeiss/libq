module

public import Libq.ExpCall
public import Libq.QuickLog

/-!
# The quick kernel of pow

`quick_pow_value` (include/q/math/detail/dd.hpp) of doubles x > 0 and e: ln x in the parts of its quick kernel, e times the
high part error-free, and `quick_exp_value` from the step that the whole exponent rounds to. The rest of the logarithm keeps
its size times e, so the error grows with |e|: `1.04·10^-19 + 1.01·10^-20·|e|` of the value, in every build.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `Y`: e·ln x rounded, from ln x's parts. -/
def quickPowY (e : α) (l : QuickParts α) : α := b.rnd (e * b.rnd (l.p + b.rnd (l.a * l.e + l.r)))
/-- What k steps leave of the exponent. -/
def quickPowRest (e : α) (l : QuickParts α) (k : ℤ) : α :=
  let h := b.twoProd e l.p
  let yl := b.rnd (e * b.rnd (l.a * l.e + l.r) + h.lo)
  b.rnd (b.rnd (-(k : α) * (lnPart 0 : α) + h.hi) + b.rnd (-(k : α) * (quickLn : α) + yl))
/-- `quick_pow_value`, with the tables as arguments. -/
def quickPowWith [FloorSemiring α] (logTable table table' : ℕ → DD α) (x e : α) : QuickParts α :=
  let l := b.quickLogPartsWith logTable x
  let k := b.quickExpSteps (b.quickPowY e l)
  b.quickExpPartsOf (table (k / 64 % 64).toNat) (table' (k % 64).toNat) (k / 4096) (b.quickPowRest e l k)
def quickPowParts [FloorSemiring α] : α → α → QuickParts α := b.quickPowWith b.quickLogTable b.expTable b.expTable'

end Machine

/-! ## The exponent -/

set_option maxHeartbeats 2000000 in
/-- **The exponent's rest**: against e·ln x less k steps of ln 2/4096. -/
theorem quickPowRest_err (b : Build) {e y : ℝ} (he : IsDouble e) (e₁ : |e| ≤ 2 ^ 33) {l : QuickParts ℝ} (lp : IsDouble l.p)
    (l₁ : |l.a * l.e| ≤ 2.22e-5) (l₂ : |l.r| ≤ 1.1e-7) (l₃ : |l.p + (l.a * l.e + l.r) - y| ≤ 8e-23)
    (hY : |b.quickPowY e l| ≤ 700) :
    let k := b.quickExpSteps (b.quickPowY e l)
    |b.quickPowRest e l k| ≤ 8.4615e-5 ∧ |b.quickPowRest e l k + k * (log 2 / 4096) - e * y| ≤ 1.93e-20 + 1.002e-20 * |e|
      ∧ |k| ≤ 4145000 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηt : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  have uu : U ≤ 1.1103e-16 := by rw [hU]; norm_num
  have c₁ := log_two_gt_d9; have c₂ := log_two_lt_d9
  have E₀ := abs_nonneg e
  norm_num at e₁
  obtain ⟨q, K⟩ := quickExpSteps_near b hY
  have parts := quickLn_near
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := b.twoProd_spec he lp
  intro k
  change |_ - ((k : ℤ) : ℝ) * _| ≤ _ at q; change |((k : ℤ) : ℝ)| ≤ _ at K
  have kb : |k| ≤ 4145000 := by
    have : |(k : ℝ)| ≤ 4145000 := by linarith
    rw [← Int.cast_abs] at this; exact_mod_cast this
  clear_value k
  unfold Machine.quickPowRest
  dsimp only
  unfold Machine.quickPowY at q hY
  set C := log 2 / 4096 with hC
  set S := l.a * l.e + l.r with hS
  have S₁ : |S| ≤ 2.231e-5 := by have := abs_add_le (l.a * l.e) l.r; linarith
  obtain ⟨w₁, w₂⟩ := rnd_bound b S₁
  set w := b.rnd S
  have uS : U * 2.231e-5 ≤ 2.4771e-21 := by linarith
  have w₃ : |w| ≤ 2.2311e-5 := by linarith
  -- the exponent as the step's choice sees it
  have z₁ := b.rnd_err (l.p + w)
  set z := b.rnd (l.p + w)
  have y₁ := b.rnd_err (e * z)
  set Y := b.rnd (e * z)
  have eY : |e * z| ≤ 700.001 := by
    have t := abs_sub_abs_le_abs_sub (e * z) Y
    rw [abs_sub_comm] at t
    have : U * |e * z| ≤ 1.1103e-16 * |e * z| := by gcongr
    linarith
  have ePw : |e * (l.p + w)| ≤ 700.002 := by
    have k₁ : |e * (z - (l.p + w))| ≤ U * |e * (l.p + w)| + 8589934592 * η := by
      rw [abs_mul]
      calc |e| * |z - (l.p + w)| ≤ |e| * (U * |l.p + w| + η) := by gcongr
        _ = U * (|e| * |l.p + w|) + |e| * η := by ring
        _ ≤ _ := by rw [abs_mul]; gcongr
    have t := abs_sub (e * z) (e * (z - (l.p + w)))
    rw [show e * z - e * (z - (l.p + w)) = e * (l.p + w) by ring] at t
    have : U * |e * (l.p + w)| ≤ 1.1103e-16 * |e * (l.p + w)| := by gcongr
    linarith
  have lpw : |e * z - e * (l.p + w)| ≤ 7.773e-14 := by
    rw [← mul_sub, abs_mul]
    calc |e| * |z - (l.p + w)| ≤ |e| * (U * |l.p + w| + η) := by gcongr
      _ = U * (|e| * |l.p + w|) + |e| * η := by ring
      _ ≤ 1.1103e-16 * 700.002 + 8589934592 * 1e-60 := by rw [← abs_mul]; gcongr
      _ ≤ _ := by norm_num
  have wy : |l.p + w - y| ≤ 2.5572e-21 := by
    have t := abs_add_le (w - S) (l.p + S - y)
    rw [show w - S + (l.p + S - y) = l.p + w - y by ring] at t
    linarith
  have ewy : |e * (l.p + w) - e * y| ≤ |e| * 2.5572e-21 := by rw [← mul_sub, abs_mul]; gcongr
  have X : |e * y - k * C| ≤ 8.46133e-5 := by
    have t₁ := abs_sub (Y - k * C) (Y - e * y)
    rw [show Y - k * C - (Y - e * y) = e * y - k * C by ring] at t₁
    have t₂ := abs_add_le (Y - e * z) (e * z - e * (l.p + w) + (e * (l.p + w) - e * y))
    rw [show Y - e * z + (e * z - e * (l.p + w) + (e * (l.p + w) - e * y)) = Y - e * y by ring] at t₂
    have t₃ := abs_add_le (e * z - e * (l.p + w)) (e * (l.p + w) - e * y)
    have u₁ : U * |e * z| ≤ 1.1103e-16 * 700.001 := by gcongr
    have u₂ : 2 * U * |Y| ≤ 2 * 1.1103e-16 * 700 := by gcongr
    linarith
  -- the two parts
  have ep : |e * l.p| ≤ 700.002 + |e| * 2.2311e-5 := by
    have t := abs_sub (e * (l.p + w)) (e * w)
    rw [show e * (l.p + w) - e * w = e * l.p by ring, abs_mul e w] at t
    have : |e| * |w| ≤ |e| * 2.2311e-5 := by gcongr
    linarith
  set h := b.twoProd e l.p
  unfold DD.val at h₃
  have uep : U * |e * l.p| ≤ 7.7722e-14 + 2.4772e-21 * |e| := by
    calc U * |e * l.p| ≤ 1.1103e-16 * (700.002 + |e| * 2.2311e-5) := by gcongr
      _ ≤ _ := by linarith
  have ew : |e * w| ≤ |e| * 2.2311e-5 := by rw [abs_mul]; gcongr
  obtain ⟨y₂, y₃⟩ := rnd_bound b (x := e * w + h.lo) (X := 2.23111e-5 * |e| + 7.78e-14) (by
    have := abs_add_le (e * w) h.lo; linarith)
  set yl := b.rnd (e * w + h.lo)
  have uy : U * (2.23111e-5 * |e| + 7.78e-14) ≤ 2.4773e-21 * |e| + 1e-29 := by
    calc _ ≤ 1.1103e-16 * (2.23111e-5 * |e| + 7.78e-14) := by gcongr
      _ ≤ _ := by linarith
  have kl : |(k : ℝ) * ((quickLn : ℚ) : ℝ)| ≤ 4137001 * 3.95e-13 := abs_mul_le K (by norm_num [quickLn, abs_le])
  have kp : |(k : ℝ) * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ)))| ≤ 4137001 * 2.9e-30 := abs_mul_le K parts
  have a₁ : |-(k : ℝ) * ((lnPart 0 : ℚ) : ℝ) + h.hi| ≤ 8.6248e-5 + 2.23112e-5 * |e| := by
    have split : -(k : ℝ) * ((lnPart 0 : ℚ) : ℝ) + h.hi = (e * y - k * C) + k * ((quickLn : ℚ) : ℝ)
        + k * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ))) + (e * (l.p + w) - e * y) - e * w - h.lo + (h.hi + h.lo - e * l.p) := by ring
    rw [split]
    have tri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ, |x₁ + x₂ + x₃ + x₄ - x₅ - x₆ + x₇| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| :=
      fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ => by
        have := abs_add_le x₁ x₂; have := abs_add_le (x₁ + x₂) x₃; have := abs_add_le (x₁ + x₂ + x₃) x₄
        have := abs_sub (x₁ + x₂ + x₃ + x₄) x₅; have := abs_sub (x₁ + x₂ + x₃ + x₄ - x₅) x₆
        have := abs_add_le (x₁ + x₂ + x₃ + x₄ - x₅ - x₆) x₇; linarith
    refine (tri _ _ _ _ _ _ _).trans ?_
    linarith
  obtain ⟨r₁, -⟩ := rnd_bound b a₁
  set A := b.rnd (-(k : ℝ) * ((lnPart 0 : ℚ) : ℝ) + h.hi)
  have uA : U * (8.6248e-5 + 2.23112e-5 * |e|) ≤ 9.5762e-21 + 2.4773e-21 * |e| := by
    calc _ ≤ 1.1103e-16 * (8.6248e-5 + 2.23112e-5 * |e|) := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨r₂, -⟩ := rnd_bound b (x := -(k : ℝ) * ((quickLn : ℚ) : ℝ) + yl) (X := 1.6342e-6 + 2.23112e-5 * |e|) (by
    have := abs_add_le (-(k : ℝ) * ((quickLn : ℚ) : ℝ)) yl
    rw [neg_mul, abs_neg] at this; rw [neg_mul]
    have : (1 + U) * (2.23111e-5 * |e| + 7.78e-14) ≤ 1.0000001 * (2.23111e-5 * |e| + 7.78e-14) := by gcongr; linarith
    linarith)
  set B := b.rnd (-(k : ℝ) * ((quickLn : ℚ) : ℝ) + yl)
  have uB : U * (1.6342e-6 + 2.23112e-5 * |e|) ≤ 1.815e-22 + 2.4773e-21 * |e| := by
    calc _ ≤ 1.1103e-16 * (1.6342e-6 + 2.23112e-5 * |e|) := by gcongr
      _ ≤ _ := by linarith
  have sum : |A + B - (e * y - k * C)| ≤ 9.7701e-21 + 9.9892e-21 * |e| := by
    have split : A + B - (e * y - k * C) = (A - (-(k : ℝ) * ((lnPart 0 : ℚ) : ℝ) + h.hi)) + (B - (-(k : ℝ) * ((quickLn : ℚ) : ℝ) + yl))
        + (yl - (e * w + h.lo)) + (h.hi + h.lo - e * l.p) + (e * (l.p + w) - e * y) + k * (C - ((lnPart 0 : ℚ) + (quickLn : ℚ))) := by ring
    rw [split]
    have tri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| :=
      fun x₁ x₂ x₃ x₄ x₅ x₆ => by
        have := abs_add_le x₁ x₂; have := abs_add_le (x₁ + x₂) x₃; have := abs_add_le (x₁ + x₂ + x₃) x₄
        have := abs_add_le (x₁ + x₂ + x₃ + x₄) x₅; have := abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆; linarith
    refine (tri _ _ _ _ _ _).trans ?_
    linarith
  obtain ⟨r₃, r₄⟩ := rnd_bound b (x := A + B) (X := 8.46134e-5) (by
    have t := abs_add_le (A + B - (e * y - k * C)) (e * y - k * C)
    rw [sub_add_cancel] at t; linarith)
  refine ⟨?_, ?_, kb⟩
  · refine r₄.trans ?_
    linarith
  · have t := abs_add_le (b.rnd (A + B) - (A + B)) (A + B - (e * y - k * C))
    rw [show b.rnd (A + B) - (A + B) + (A + B - (e * y - k * C)) = b.rnd (A + B) + k * C - e * y by ring] at t
    linarith

/-! ## The kernel -/

set_option maxHeartbeats 1000000 in
/-- **The quick kernel of x^e**, in every build. -/
theorem quickPow_near (b : Build) {x e : ℝ} (hx : IsDouble x) (x₀ : 1 / 2 ^ 1000 ≤ x) (x₁ : x ≤ 2 ^ 1000) (he : IsDouble e)
    (e₁ : |e| ≤ 2 ^ 33) (hY : |b.quickPowY e (b.quickLogParts x)| ≤ 700) :
    0 ≤ (b.quickPowParts x e).p ∧ (b.quickPowParts x e).Near (exp (e * log x))
      ((1.04e-19 + 1.01e-20 * |e|) * (b.quickPowParts x e).p + 40 * η) (8.5e-5 * (b.quickPowParts x e).p + 11 * η) := by
  obtain ⟨l₁, -, -, -, l₅, l₆, l₇⟩ := quickLogParts_near b hx x₀ x₁
  obtain ⟨r₁, r₂, k₁⟩ := quickPowRest_err b he e₁ l₁ l₅ l₆ l₇ hY
  set l := b.quickLogParts x
  set k := b.quickExpSteps (b.quickPowY e l)
  set r := b.quickPowRest e l k
  have hU := U_val; have hη := η_pos
  -- exp of what the parts stand for, and from there to e·ln x
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇⟩ := quickExpOf_all b (x := r + k * (log 2 / 4096)) r₁ (by
    rw [show r - (r + k * (log 2 / 4096) - k * (log 2 / 4096)) = 0 by ring, abs_zero, hU]; norm_num) k₁
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ := quickExpOf_parts b (v := b.quickPowParts x e) rfl (b.rnd_double _) v₁ v₃ v₅ v₆ v₇
  set v := b.quickPowParts x e
  have p₀ : 0 < v.p := lt_of_lt_of_le (by positivity) w₅
  have ηp : 40 * η ≤ 1e-16 * v.p := by
    have c : (2 : ℝ) ^ (-1015 : ℤ) = 2 ^ 60 * η := by unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [c] at w₅; norm_num at w₅; linarith
  have ae : |v.a * v.e| ≤ v.p * 8.462e-5 := by
    rw [abs_mul, show v.a = v.p from rfl, abs_of_pos p₀]; gcongr; exact v₇
  have vr : |v.r| ≤ 3.1 * U * v.p + 11 * η := v₆
  have ur : 3.1 * U * v.p ≤ 1e-15 * v.p := by gcongr; rw [hU]; norm_num
  have rest := abs_add_le (v.a * v.e) v.r
  refine ⟨p₀.le, w₁, w₂, w₃, w₄.trans (by norm_num), by linarith, ?_⟩
  set X := r + k * (log 2 / 4096)
  have big : exp X ≤ 1.0001 * v.p := by
    have t := abs_sub_abs_le_abs_sub (exp X) (v.p + (v.a * v.e + v.r))
    rw [abs_sub_comm (exp X), abs_of_pos (exp_pos _)] at t
    have t₂ := abs_add_le v.p (v.a * v.e + v.r)
    rw [abs_of_pos p₀] at t₂
    have : 0 ≤ U * (|v.r| + |v.a * v.e + v.r|) := by have := U_pos; positivity
    linarith
  have E₀ := abs_nonneg e
  norm_num at e₁
  have move : |exp X - exp (e * log x)| ≤ (1.96e-20 + 1.005e-20 * |e|) * v.p := by
    have s := abs_exp_sub_one_le (d := e * log x - X) (by rw [abs_sub_comm]; linarith)
    have eq : exp X - exp (e * log x) = -(exp X * (exp (e * log x - X) - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
    rw [eq, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
    rw [abs_sub_comm (e * log x)] at s
    calc _ ≤ (1.0001 * v.p) * (1.002 * (1.93e-20 + 1.002e-20 * |e|)) := by
          gcongr; refine s.trans ?_; linarith
      _ = (1.0001 * 1.002) * ((1.93e-20 + 1.002e-20 * |e|) * v.p) := by ring
      _ ≤ _ := by
          have : 0 ≤ |e| * v.p := by positivity
          linarith
  have t := abs_add_le (v.p + (v.a * v.e + v.r) - exp X) (exp X - exp (e * log x))
  rw [sub_add_sub_cancel] at t
  have : 0 ≤ |e| * v.p := by positivity
  linarith

/-- Where the code takes the kernel's answer, the exponent is within `ddPow_result`'s range. -/
theorem quickPow_range (b : Build) {x e : ℝ} (hx : IsDouble x) (x₀ : 1 / 2 ^ 1000 ≤ x) (x₁ : x ≤ 2 ^ 1000) (he : IsDouble e)
    (e₁ : |e| ≤ 2 ^ 33) (hY : |b.quickPowY e (b.quickLogParts x)| ≤ 700) : |e * log x| ≤ 702 := by
  obtain ⟨l₁, -, -, -, l₅, l₆, l₇⟩ := quickLogParts_near b hx x₀ x₁
  obtain ⟨r₁, r₂, k₁⟩ := quickPowRest_err b he e₁ l₁ l₅ l₆ l₇ hY
  set r := b.quickPowRest e (b.quickLogParts x) (b.quickExpSteps (b.quickPowY e (b.quickLogParts x)))
  set k := b.quickExpSteps (b.quickPowY e (b.quickLogParts x))
  have K : |(k : ℝ)| ≤ 4145000 := by rw [← Int.cast_abs]; exact_mod_cast k₁
  have c : |log 2 / 4096| ≤ 1.6923e-4 := by
    have := log_two_gt_d9; have := log_two_lt_d9
    rw [abs_of_pos (by linarith)]; linarith
  have m := abs_mul_le K c
  have t := abs_sub (r + k * (log 2 / 4096)) (r + k * (log 2 / 4096) - e * log x)
  rw [sub_sub_cancel] at t
  have t₂ := abs_add_le r (k * (log 2 / 4096))
  norm_num at e₁
  linarith

end Libq
