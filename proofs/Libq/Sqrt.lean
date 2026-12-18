module

public import Libq.RootCore

/-!
# sqrt and hypot on the fast tiers

`std::sqrt` is correctly rounded, and `dd::sqrt` (include/q/math/detail/dd.hpp) adds one Newton step to it; hypot is the
root of x² + y², whose error it halves.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- The bound of `fp_attempt` for `fp_sqrt`: `sqrt_rel·v`, and an inexact input's rounding times |v/x|. -/
def sqrtBound (rel re x v : α) : α :=
  if re = 0 then b.rnd (rel * v) else b.rnd (b.prod 70 rel v + b.prod 71 (b.rnd (re * |x|)) |b.rnd (v / x)|)
/-- `fp_hypot`, and the bound of `fp_attempt_hypot`. -/
def hypot (x y : α) : α := b.root (b.rnd (x * x + b.rnd (y * y)))
def hypotBound (rel rx ry x y v : α) : α :=
  b.rnd (b.rnd (b.rnd (b.prod 72 rel v + 1 / 2 ^ 500) + b.prod 73 rx |x|) + b.prod 74 ry |y|)

/-- `dd::sqrt`, and the bound of `sqrt` and `hypot` with it. -/
def ddSqrt (x : DD α) : DD α :=
  if 0 < x.hi then
    let y := b.root x.hi
    b.fastTwoSum y (b.rnd (b.rnd (b.rnd (x.hi - y * y) + x.lo) / (2 * y)))
  else ⟨0, 0⟩
def ddHypot (x y : DD α) : DD α := b.ddSqrt (b.ddAdd (b.ddSqr x) (b.ddSqr y))
def ddRootBound (rel v : α) : α := b.rnd (b.prod 75 rel v + 1 / 2 ^ 500)
def ddHypotBound (rel rx ry x y v : α) : α :=
  b.rnd (b.ddRootBound rel v + b.rnd (b.prod 73 rx |x| + b.prod 74 ry |y|))
end Machine

/-! ## The double tier -/

/-- A root from an argument nearby. -/
theorem sqrt_near {s t ε : ℝ} (t₀ : 0 < t) (h : |s - t| ≤ ε * t) (hε : ε ≤ 1 / 1000) : |√s - √t| ≤ 0.5006 * ε * √t := by
  have ε₀ : 0 ≤ ε := by
    have := (abs_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this t₀
  have s₀ : 0 < s := by have := (abs_le.1 h).1; nlinarith
  have T := sqrt_pos.2 t₀
  have hS := sqrt_nonneg s
  have e : (√s - √t) * (√s + √t) = s - t := by
    have := mul_self_sqrt s₀.le; have := mul_self_sqrt t₀.le; linarith [mul_comm (√s) (√t)]
  have big : 0.999 * √t ≤ √s := by
    refine le_sqrt_of_sq_le ?_
    have := (abs_le.1 h).1
    rw [mul_pow, sq_sqrt t₀.le]; nlinarith
  have p : |√s - √t| * (√s + √t) ≤ ε * t := by rw [← abs_of_pos (by linarith : 0 < √s + √t), ← abs_mul, e]; exact h
  have q : |√s - √t| * (1.999 * √t) ≤ ε * (√t * √t) := by
    rw [mul_self_sqrt t₀.le]
    exact le_trans (by gcongr; linarith) p
  have r : |√s - √t| * 1.999 ≤ ε * √t := le_of_mul_le_mul_right (by linarith) T
  have : 0 ≤ ε * √t := by positivity
  linarith

theorem root_err (b : Build) (x : ℝ) : |b.root x - √x| ≤ U * √x + η := by
  have := b.rnd_err √x
  rwa [← b.root_eq, abs_of_nonneg (sqrt_nonneg x)] at this

theorem small_facts : η ≤ 1 / 2 ^ 250 := by
  have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
  rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem two_five_hundred : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2 ^ 250 := by
  have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
  rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **sqrt on the double tier**, for `x` from 2^-64 to 2^64. -/
theorem sqrt_kernel (b : Build) {rel : ℝ} (h₁ : 1.0000000001 * U ≤ rel) {x X re : ℝ} (x₀ : 1 / 2 ^ 64 ≤ x) (x₁ : x ≤ 2 ^ 64)
    (near : |X - x| ≤ re * |X|) (r₀ : 0 ≤ re) (r₁ : re ≤ 1 / 2 ^ 50) :
    KernelResult (b.root X) (b.sqrtBound rel re X (b.root X)) √x
      ∧ |b.root X - √x| + 0.075 * (U * |b.root X|) ≤ 5 / 4 * b.sqrtBound rel re X (b.root X) := by
  have hU := U_val
  have hη := η_pos
  have ηs := small_facts
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x₀
  have relX : re * |X| ≤ 1 / 2 ^ 50 * |X| := by gcongr
  have X₀ : 0 < X := by
    by_contra hc
    push Not at hc
    rw [abs_of_nonpos hc] at near relX
    have := (abs_le.1 near).1
    norm_num at relX; linarith
  rw [abs_of_pos X₀] at near relX
  have X₁ : 1 / 2 ^ 65 ≤ X := by
    have := (abs_le.1 near).1
    norm_num at relX x₀ ⊢; linarith
  have X₂ : X ≤ 2 ^ 65 := by
    have := (abs_le.1 near).2
    norm_num at relX x₁ ⊢; linarith
  have S₀ := sqrt_pos.2 X₀
  have S₁ : 1 / 2 ^ 33 ≤ √X := le_sqrt_of_sq_le (le_trans (by norm_num) X₁)
  have SS := mul_self_sqrt X₀.le
  have e := root_err b X
  set S := √X
  set v := b.root X
  obtain ⟨e₁, e₂⟩ := abs_le.1 e
  have Uη : η ≤ 1e-20 * (U * S) := by rw [hU]; norm_num at ηs S₁ ⊢; linarith
  have US : 0 < U * S := mul_pos U_pos S₀
  have v₁ : 0.9999999 * S ≤ v := by rw [hU] at *; linarith
  have v₂ : v ≤ 1.0000001 * S := by rw [hU] at *; linarith
  have v₀ : 0 < v := by linarith
  have vd : IsDouble v := by change IsDouble (b.root X); rw [b.root_eq]; exact b.rnd_double _
  -- the input's rounding
  have mv : |S - √x| ≤ re * S := by
    have T := sqrt_nonneg x
    have e : (S - √x) * (S + √x) = X - x := by have := mul_self_sqrt xp.le; linarith [mul_comm S √x]
    have p : |S - √x| * (S + √x) ≤ re * X := by rw [← abs_of_pos (by linarith : 0 < S + √x), ← abs_mul, e]; exact near
    have q : |S - √x| * S ≤ re * S * S := by
      calc _ ≤ |S - √x| * (S + √x) := by gcongr; linarith
        _ ≤ _ := by rw [mul_assoc, SS]; exact p
    exact le_of_mul_le_mul_right q S₀
  have reS : 0 ≤ re * S := by positivity
  have close : |v - √x| ≤ 1.0001 * (U * S) + re * S := by
    calc |v - √x| = |(v - S) + (S - √x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- and the bound
  have U₀ := U_pos
  have R₀ : 0 < rel := lt_of_lt_of_le (by positivity) h₁
  have rv : 1.0000000001 * (U * v) ≤ rel * v := by rw [← mul_assoc]; gcongr
  have Uv : 0.9999999 * (U * S) ≤ U * v := by
    calc _ = U * (0.9999999 * S) := by ring
      _ ≤ _ := by gcongr
  have plain := rnd_ge b (by positivity : 0 ≤ rel * v)
  have plain' : 1.00000000005 * (U * v) ≤ b.rnd (rel * v) := by rw [hU] at plain rv Uv Uη ⊢; linarith
  have tiny : (2 : ℝ) ^ (-500 : ℤ) ≤ U * v := by
    refine two_five_hundred.trans ?_
    rw [hU]; norm_num at S₁ v₁ ⊢; linarith
  -- with the input's part, where there is one
  have whole : b.rnd (rel * v) ≤ b.sqrtBound rel re X v ∧ 0.999 * (U * v + re * v) ≤ b.sqrtBound rel re X v := by
    unfold Machine.sqrtBound
    split_ifs with h
    · rw [h, zero_mul, add_zero]; exact ⟨le_rfl, by linarith⟩
    have V₁ : 1 / 2 ^ 100 ≤ v / X := by
      rw [le_div_iff₀ X₀]
      norm_num at X₂ S₁ v₁ ⊢; linarith
    have V₀ : 0 < v / X := by positivity
    have e₃ := rnd_ge b V₀.le
    have e₄ := (abs_le.1 (b.rnd_err (v / X))).2
    rw [abs_of_pos V₀] at e₄
    have Q₀ := b.rnd_nonneg V₀.le
    rw [abs_of_nonneg Q₀, abs_of_pos X₀]
    have rX : 0 ≤ re * X := by positivity
    have e₅ := rnd_ge b rX
    have A₀ := b.rnd_nonneg rX
    set Q := b.rnd (v / X)
    set A := b.rnd (re * X)
    have Q₁ : 0.9999999 * (v / X) ≤ Q := by rw [hU] at e₃; norm_num at ηs V₁ e₃ ⊢; linarith
    have p₀ : ∀ {n x y}, 0 ≤ x → 0 ≤ y → 0 ≤ b.prod n x y := fun {n x y} hx hy => by
      unfold Machine.prod; split_ifs
      · positivity
      · exact b.rnd_nonneg (by positivity)
    have p₁ := p₀ (n := 71) A₀ Q₀
    have e₆ := prod_ge b 71 A₀ Q₀
    constructor
    · unfold Machine.prod at p₁ ⊢
      split_ifs at p₁ ⊢ <;> first
        | exact b.rnd_mono (by linarith)
        | calc b.rnd (rel * v) = b.rnd (b.rnd (rel * v)) := (b.rnd_eq (b.rnd_double _)).symm
            _ ≤ _ := b.rnd_mono (by linarith)
    · have AQ : (0.9999999 * (re * X) - η) * Q ≤ A * Q := by gcongr; rw [hU] at e₅; linarith
      have XQ : re * X * (0.9999999 * (v / X)) ≤ re * X * Q := by gcongr
      have cv : re * X * (0.9999999 * (v / X)) = 0.9999999 * (re * v) := by field_simp
      rw [cv] at XQ
      have Vs : v / X ≤ 2 ^ 34 := by
        rw [div_le_iff₀ X₀]
        have h₁ : (1 : ℝ) ≤ 2 ^ 33 * S := by norm_num at S₁ ⊢; linarith
        have h₂ : S * 1 ≤ S * (2 ^ 33 * S) := by gcongr
        norm_num at h₂ ⊢; linarith
      have ηQ : η * Q ≤ 1e-6 * (U * v) := by
        have h₁ : Q ≤ 2 ^ 35 := by rw [hU] at e₄; norm_num at Vs ηs ⊢; linarith
        have h₂ : η * Q ≤ 1 / 2 ^ 250 * 2 ^ 35 := by gcongr
        rw [hU]; norm_num at h₂ S₁ v₁ ⊢; linarith
      have e₇ := prod_ge b 70 R₀.le v₀.le
      have e₈ := rnd_ge b (add_nonneg (p₀ (n := 70) R₀.le v₀.le) p₁)
      have rv₀ : 0 ≤ re * v := by positivity
      rw [hU] at e₆ e₇ e₈ rv Uv Uη ηQ ⊢; linarith
  obtain ⟨g₁, g₂⟩ := whole
  have S₂ : S ≤ 1.0000002 * v := by linarith
  have S₃ : re * S ≤ re * (1.0000002 * v) := by gcongr
  have rv₀ : 0 ≤ re * v := by positivity
  refine ⟨⟨vd, by linarith, by rw [abs_of_pos v₀]; linarith, by linarith⟩, ?_⟩
  rw [abs_of_pos v₀]; linarith

/-- hypot moves by no more than its arguments together. -/
theorem hypot_move (a c d e : ℝ) : |√(a ^ 2 + c ^ 2) - √(d ^ 2 + e ^ 2)| ≤ |a - d| + |c - e| := by
  have one : ∀ a c d e : ℝ, √(a ^ 2 + c ^ 2) ≤ √(d ^ 2 + e ^ 2) + (|a - d| + |c - e|) := fun a c d e => by
    have q₀ := sqrt_nonneg (d ^ 2 + e ^ 2)
    have qq := sq_sqrt (by positivity : 0 ≤ d ^ 2 + e ^ 2)
    have qd : |d| ≤ √(d ^ 2 + e ^ 2) := abs_le_sqrt (by linarith [sq_nonneg e])
    have qe : |e| ≤ √(d ^ 2 + e ^ 2) := abs_le_sqrt (by linarith [sq_nonneg d])
    set q := √(d ^ 2 + e ^ 2)
    have u₀ := abs_nonneg (a - d); have w₀ := abs_nonneg (c - e)
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have ha : a ^ 2 ≤ (|d| + |a - d|) ^ 2 := by
      rw [← sq_abs a]; gcongr
      calc |a| = |d + (a - d)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have hc : c ^ 2 ≤ (|e| + |c - e|) ^ 2 := by
      rw [← sq_abs c]; gcongr
      calc |c| = |e + (c - e)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have p₁ : |d| * |a - d| ≤ q * |a - d| := by gcongr
    have p₂ : |e| * |c - e| ≤ q * |c - e| := by gcongr
    have d₂ := sq_abs d; have e₂ := sq_abs e
    nlinarith [mul_nonneg u₀ w₀]
  rw [abs_le]
  constructor
  · have := one d e a c; rw [abs_sub_comm d a, abs_sub_comm e c] at this; linarith
  · have := one a c d e; linarith

set_option maxHeartbeats 1000000 in
/-- **hypot on the double tier**, for inputs that are 0 or at least 2^-65 in magnitude. -/
theorem hypot_kernel (b : Build) {rel : ℝ} (h₁ : 2 * U ≤ rel) {x y X Y rx ry : ℝ} (hx : |X - x| ≤ rx * |X|)
    (hy : |Y - y| ≤ ry * |Y|) (rx₀ : 0 ≤ rx) (ry₀ : 0 ≤ ry) (nx : X = 0 ∨ 1 / 2 ^ 65 ≤ |X|) (ny : Y = 0 ∨ 1 / 2 ^ 65 ≤ |Y|) :
    KernelResult (b.hypot X Y) (b.hypotBound rel rx ry X Y (b.hypot X Y)) √(x ^ 2 + y ^ 2)
      ∧ |b.hypot X Y - √(x ^ 2 + y ^ 2)| + 0.075 * (U * |b.hypot X Y|) ≤ 5 / 4 * b.hypotBound rel rx ry X Y (b.hypot X Y) := by
  have hU := U_val
  have hη := η_pos
  have U₀ := U_pos
  have ηs := small_facts
  have R₀ : 0 < rel := lt_of_lt_of_le (by positivity) h₁
  have vd : IsDouble (b.hypot X Y) := by unfold Machine.hypot; rw [b.root_eq]; exact b.rnd_double _
  have v₀ : 0 ≤ b.hypot X Y := by unfold Machine.hypot; rw [b.root_eq]; exact b.rnd_nonneg (sqrt_nonneg _)
  -- the value against the root of the squares read
  have close : |b.hypot X Y - √(X ^ 2 + Y ^ 2)| ≤ 2.002 * (U * b.hypot X Y) + η := by
    by_cases h₀ : X = 0 ∧ Y = 0
    · obtain ⟨rfl, rfl⟩ := h₀
      have : b.hypot 0 0 = 0 := by unfold Machine.hypot; simp [b.root_eq, b.rnd_eq isDouble_zero]
      rw [this]; simp; exact hη.le
    have T₀ : 1 / 2 ^ 130 ≤ X ^ 2 + Y ^ 2 := by
      have one : ∀ Z : ℝ, 1 / 2 ^ 65 ≤ |Z| → 1 / 2 ^ 130 ≤ Z ^ 2 := fun Z h => by
        rw [← sq_abs]; calc (1 : ℝ) / 2 ^ 130 = (1 / 2 ^ 65) ^ 2 := by norm_num
                         _ ≤ _ := by gcongr
      rcases nx with hX | hX
      · rcases ny with hY | hY
        · exact absurd ⟨hX, hY⟩ h₀
        · linarith [one Y hY, sq_nonneg X]
      · linarith [one X hX, sq_nonneg Y]
    set t := X ^ 2 + Y ^ 2 with ht
    have tp : 0 < t := lt_of_lt_of_le (by positivity) T₀
    have e₁ := b.rnd_err (Y * Y)
    have e₂ := b.rnd_err (X * X + b.rnd (Y * Y))
    have y₂ := b.rnd_nonneg (mul_self_nonneg Y)
    have XX := mul_self_nonneg X; have YY := mul_self_nonneg Y
    rw [abs_of_nonneg YY] at e₁
    rw [abs_of_nonneg (add_nonneg XX y₂)] at e₂
    unfold Machine.hypot at v₀ ⊢
    set r := b.rnd (Y * Y)
    set s := b.rnd (X * X + r)
    have tt : t = X * X + Y * Y := by rw [ht]; ring
    have st : |s - t| ≤ 2.00001 * U * t := by
      have a := abs_le.1 e₁
      calc |s - t| = |(s - (X * X + r)) + (r - Y * Y)| := by rw [tt]; congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by rw [hU] at *; norm_num at ηs T₀ ⊢; linarith
    have near := sqrt_near tp st (by rw [hU]; norm_num)
    have e₃ := root_err b s
    have T := sqrt_pos.2 tp
    have T₁ : 1 / 2 ^ 65 ≤ √t := le_sqrt_of_sq_le (le_trans (by norm_num) T₀)
    set v := b.root s
    have n := abs_le.1 near
    have UT : 0 < U * √t := by positivity
    have S₁ : √s ≤ 1.001 * √t := by rw [hU] at n; linarith [n.2]
    have Us : U * √s ≤ U * (1.001 * √t) := by gcongr
    have tri : |v - √t| ≤ 2.0015 * (U * √t) + η := by
      calc |v - √t| = |(v - √s) + (√s - √t)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by rw [hU] at *; linarith
    have T₂ : √t ≤ 1.0001 * v := by
      have := (abs_le.1 tri).1
      rw [hU] at this; norm_num at ηs T₁ ⊢; linarith
    have : U * √t ≤ U * (1.0001 * v) := by gcongr
    linarith
  set v := b.hypot X Y
  -- the inputs' roundings, and the bound
  have mv := hypot_move X Y x y
  have i₁ : 0 ≤ rx * |X| := by positivity
  have i₂ : 0 ≤ ry * |Y| := by positivity
  have rv₀ : 0 ≤ rel * v := by positivity
  have rv : 2 * (U * v) ≤ rel * v := by rw [← mul_assoc]; gcongr
  have Uv : 0 ≤ U * v := by positivity
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have p₀ : ∀ {n x y}, 0 ≤ x → 0 ≤ y → 0 ≤ b.prod n x y := fun {n x y} hx hy => by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  have q₁ := relTiny_ge b 72 R₀.le v₀
  have d₁ : 2 ^ (-500 : ℤ) ≤ b.rnd (b.prod 72 rel v + 1 / 2 ^ 500) := by
    calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by rw [e]; linarith [p₀ (n := 72) R₀.le v₀])
  have up : ∀ {A B : ℝ}, IsDouble A → 0 ≤ B → A ≤ b.rnd (A + B) := fun {A B} dA hB => by
    calc A = b.rnd A := (b.rnd_eq dA).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  unfold Machine.hypotBound
  set A₁ := b.rnd (b.prod 72 rel v + 1 / 2 ^ 500)
  have A₀ : 0 ≤ A₁ := le_trans (by positivity) d₁
  have d₂ := up (b.rnd_double _ : IsDouble A₁) (p₀ (n := 73) rx₀ (abs_nonneg X))
  obtain ⟨q₂, -⟩ := rel_step b 73 A₀ rx₀ (abs_nonneg X)
  set A₂ := b.rnd (A₁ + b.prod 73 rx |X|)
  have d₃ := up (b.rnd_double _ : IsDouble A₂) (p₀ (n := 74) ry₀ (abs_nonneg Y))
  obtain ⟨q₃, -⟩ := rel_step b 74 (A₀.trans d₂) ry₀ (abs_nonneg Y)
  set B := b.rnd (A₂ + b.prod 74 ry |Y|)
  have big : 0.999 * (rel * v + rx * |X| + ry * |Y|) + 900 * η ≤ B := by linarith
  have total : |v - √(x ^ 2 + y ^ 2)| ≤ 2.002 * (U * v) + η + (rx * |X| + ry * |Y|) := by
    calc _ = |(v - √(X ^ 2 + Y ^ 2)) + (√(X ^ 2 + Y ^ 2) - √(x ^ 2 + y ^ 2))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  refine ⟨⟨vd, d₁.trans (d₂.trans d₃), by rw [abs_of_nonneg v₀]; linarith, by linarith⟩, ?_⟩
  rw [abs_of_nonneg v₀]; linarith

/-! ## The double-double tier -/

set_option maxHeartbeats 1000000 in
/-- **`dd::sqrt`**: one Newton step from the rounded root, within 5.3·U² of √x. -/
theorem ddSqrt_err (b : Build) {x : DD ℝ} (o : x.Ok) (h₀ : 2 ^ (-600 : ℤ) ≤ x.hi) :
    (b.ddSqrt x).Ok ∧ 0 < (b.ddSqrt x).hi ∧ |(b.ddSqrt x).val - √x.val| ≤ 5.3 * (U * U) * (b.ddSqrt x).hi
      ∧ √x.val ≤ 1.0001 * (b.ddSqrt x).hi := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  have X₀ : 0 < x.hi := lt_of_lt_of_le (by positivity) h₀
  have S₀ := sqrt_pos.2 X₀
  have SS := mul_self_sqrt X₀.le
  have l := o.small
  rw [abs_of_pos X₀] at l
  -- nothing here comes near the least doubles
  have ηh : η ≤ 1e-9 * (U * U * x.hi) := by
    have e : η ≤ 2 ^ (-137 : ℤ) * 2 ^ (-600 : ℤ) := by
      unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (2 : ℝ) ^ (-137 : ℤ) * 2 ^ (-600 : ℤ) ≤ 2 ^ (-137 : ℤ) * x.hi := by gcongr
    have c : (2 : ℝ) ^ (-137 : ℤ) ≤ 1e-9 * (U * U) := by rw [hU]; norm_num
    calc η ≤ 2 ^ (-137 : ℤ) * x.hi := e.trans this
      _ ≤ 1e-9 * (U * U) * x.hi := by gcongr
      _ = _ := by ring
  have S₁ : (2 : ℝ) ^ (-300 : ℤ) ≤ √x.hi := by
    refine le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h₀)
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  have ηS : η ≤ 1e-9 * (U * U * √x.hi) := by
    have e : η ≤ 2 ^ (-137 : ℤ) * 2 ^ (-300 : ℤ) := by
      unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (2 : ℝ) ^ (-137 : ℤ) * 2 ^ (-300 : ℤ) ≤ 2 ^ (-137 : ℤ) * √x.hi := by gcongr
    have c : (2 : ℝ) ^ (-137 : ℤ) ≤ 1e-9 * (U * U) := by rw [hU]; norm_num
    calc η ≤ 2 ^ (-137 : ℤ) * √x.hi := e.trans this
      _ ≤ 1e-9 * (U * U) * √x.hi := by gcongr
      _ = _ := by ring
  have e₁ := root_err b x.hi
  unfold Machine.ddSqrt
  rw [ite_eq_left X₀]
  dsimp only
  have yd : IsDouble (b.root x.hi) := by rw [b.root_eq]; exact b.rnd_double _
  set S := √x.hi
  set y := b.root x.hi
  have UUS : 0 < U * U * S := by positivity
  have US : 0 < U * S := by positivity
  have y₁ : |y - S| ≤ 1.0001 * (U * S) := by rw [hU] at *; linarith
  have yb := abs_le.1 y₁
  have y₂ : 0.9999 * S ≤ y := by rw [hU] at yb; linarith [yb.1]
  have y₃ : y ≤ 1.0001 * S := by rw [hU] at yb; linarith [yb.2]
  have y₀ : 0 < y := by linarith
  -- the residual, the low part and the quotient
  have Uh : 0 < U * x.hi := by positivity
  have UUh : 0 < U * U * x.hi := by positivity
  have r₁ : |x.hi - y * y| ≤ 2.001 * (U * x.hi) := by
    have : x.hi - y * y = -(y - S) * (y + S) := by rw [← SS]; ring
    rw [this, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < y + S)]
    calc _ ≤ 1.0001 * (U * S) * (2.0001 * S) := by gcongr; linarith
      _ = 2.00030001 * (U * (S * S)) := by ring
      _ ≤ _ := by rw [SS]; linarith
  have e₂ := b.rnd_err (x.hi - y * y)
  set r := b.rnd (x.hi - y * y)
  have e₃ := b.rnd_err (r + x.lo)
  set n := b.rnd (r + x.lo)
  have e₄ := b.rnd_err (n / (2 * y))
  set q := b.rnd (n / (2 * y))
  have r₂ : |r| ≤ 2.0011 * (U * x.hi) := by
    calc |r| = |(x.hi - y * y) + (r - (x.hi - y * y))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  have rl := abs_add_le r x.lo
  have n₁ : |n - (x.hi + x.lo - y * y)| ≤ 5.01 * (U * U * x.hi) := by
    calc _ = |(n - (r + x.lo)) + (r - (x.hi - y * y))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  have res : |x.hi + x.lo - y * y| ≤ 3.0011 * (U * x.hi) := by
    calc _ = |(x.hi - y * y) + x.lo| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hS : ∀ {k z : ℝ}, |z| ≤ k * x.hi → 0 ≤ k → |z / (2 * y)| ≤ 0.50006 * (k * S) := fun {k z} hz hk => by
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * y), div_le_iff₀ (by linarith)]
    calc |z| ≤ k * (S * S) := by rw [SS]; exact hz
      _ = k * S * S := by ring
      _ ≤ k * S * (1.00011 * y) := by gcongr; linarith
      _ ≤ _ := by
        have : 0 ≤ k * S * y := by positivity
        linarith
  have d₁ := hS (k := 5.01 * (U * U)) (by rw [mul_assoc]; exact n₁) (by positivity)
  have d₂ := hS (k := 3.0011 * U) (by rw [mul_assoc]; exact res) (by positivity)
  have q₁ : |n / (2 * y)| ≤ 1.50085 * (U * S) := by
    have e : n / (2 * y) = (x.hi + x.lo - y * y) / (2 * y) + (n - (x.hi + x.lo - y * y)) / (2 * y) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith
  have q₂ : |q - (x.hi + x.lo - y * y) / (2 * y)| ≤ 4.01 * (U * U * S) := by
    have e : q - (x.hi + x.lo - y * y) / (2 * y) = (q - n / (2 * y)) + (n - (x.hi + x.lo - y * y)) / (2 * y) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith
  have q₃ : |q| ≤ 1.5009 * (U * S) := by
    calc |q| = |n / (2 * y) + (q - n / (2 * y))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  obtain ⟨o₁, o₂, o₃⟩ := b.fastTwoSum_spec yd (b.rnd_double _ : IsDouble q) (Build.leads_of (by
    rw [abs_of_pos y₀]; have := Build.slack_pos; rw [hU] at q₃; linarith))
  -- Newton's step from y: what is left is the square of its error
  have t₀ : 0 < x.val := by
    have := abs_le.1 l; change 0 < x.hi + x.lo; rw [hU] at this; linarith [this.1]
  have T₀ := sqrt_pos.2 t₀
  have TT := mul_self_sqrt t₀.le
  have Tn : |√x.val - y| ≤ 1.503 * (U * S) := by
    have e : (√x.val - y) * (√x.val + y) = x.hi + x.lo - y * y := by
      have : √x.val * √x.val = x.hi + x.lo := TT
      linarith [mul_comm (√x.val) y]
    have p : |√x.val - y| * (√x.val + y) ≤ 3.0011 * (U * x.hi) := by
      rw [← abs_of_pos (by linarith : 0 < √x.val + y), ← abs_mul, e]; exact res
    have T₁ : 0.9999 * S ≤ √x.val := by
      refine le_sqrt_of_sq_le ?_
      have := (abs_le.1 l).1
      change _ ≤ x.hi + x.lo
      rw [mul_pow, sq S, SS]; rw [hU] at this; linarith
    have q : |√x.val - y| * (1.9998 * S) ≤ 3.0011 * U * S * S := by
      calc _ ≤ |√x.val - y| * (√x.val + y) := by gcongr; linarith
        _ ≤ _ := p.trans (le_of_eq (by rw [← SS]; ring))
    have q' : |√x.val - y| * 1.9998 * S ≤ 3.0011 * U * S * S := by linarith
    have := le_of_mul_le_mul_right q' S₀
    linarith
  have newton : |y + (x.hi + x.lo - y * y) / (2 * y) - √x.val| ≤ 1.131 * (U * U * S) := by
    have e : y + (x.hi + x.lo - y * y) / (2 * y) - √x.val = (√x.val - y) ^ 2 / (2 * y) := by
      have : x.hi + x.lo = √x.val * √x.val := TT.symm
      rw [this]; field_simp; ring
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith), ← sq_abs]
    calc |√x.val - y| ^ 2 ≤ (1.503 * (U * S)) ^ 2 := by gcongr
      _ = 2.259009 * (U * U * S) * S := by ring
      _ ≤ 2.259009 * (U * U * S) * (1.00011 * y) := by gcongr; linarith
      _ ≤ _ := by
        have : 0 ≤ U * U * S * y := by positivity
        linarith
  have hi₁ : S ≤ 1.0002 * (b.fastTwoSum y q).hi := by
    rw [o₃]
    have := abs_le.1 (b.rnd_err (y + q))
    have s₁ := abs_le.1 (abs_add_le y q |>.trans (by rw [abs_of_pos y₀]) : |y + q| ≤ y + |q|)
    have s₂ := abs_le.1 q₃
    have : b.rnd (y + q) ≥ (y + q) - (U * |y + q| + η) := by linarith [this.1]
    have : |y + q| ≤ y + |q| := (abs_add_le _ _).trans (by rw [abs_of_pos y₀])
    rw [hU] at *; linarith [s₂.1]
  have H₀ : 0 < (b.fastTwoSum y q).hi := by linarith
  have total : |(b.fastTwoSum y q).val - √x.val| ≤ 5.15 * (U * U * S) := by
    rw [o₂]
    calc _ = |(y + (x.hi + x.lo - y * y) / (2 * y) - √x.val) + (q - (x.hi + x.lo - y * y) / (2 * y))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have UUS' : U * U * S ≤ U * U * (1.0002 * (b.fastTwoSum y q).hi) := by gcongr
  refine ⟨o₁, H₀, total.trans (by linarith), ?_⟩
  have a := (abs_le.1 total).1
  have c := o₁.val_le
  rw [abs_of_pos H₀] at c
  have d := le_abs_self (b.fastTwoSum y q).val
  rw [hU] at *; linarith

theorem ddSqrt_zero (b : Build) {x : DD ℝ} (h : x.hi = 0) : b.ddSqrt x = ⟨0, 0⟩ := by
  unfold Machine.ddSqrt; rw [ite_eq_right (by rw [h]; exact lt_irrefl 0)]

/-- What a reading of 0 gives. -/
theorem ddRead_zero (b : Build) {rd : DdReading} (h : rd.Fits 0) : (b.ddRead ((0 : ℚ) : ℝ) rd).hi = 0 := by
  obtain ⟨o, -, r⟩ := ddRead_near b h
  have v : (b.ddRead ((0 : ℚ) : ℝ) rd).val = 0 := by simpa using r
  have l := o.hi_le
  rw [v] at l; simpa using l

/-- What is read of an input from 2^-256 up. -/
theorem ddRead_tiny (b : Build) {x : ℚ} {rd : DdReading} (h : rd.Fits x) (x₀ : 1 / 2 ^ 256 ≤ (x : ℝ)) :
    (b.ddRead (x : ℝ) rd).Ok ∧ |(b.ddRead (x : ℝ) rd).val - x| ≤ ((rd.rel : ℚ) : ℝ) * (b.ddRead (x : ℝ) rd).hi
      ∧ 0.999 * x ≤ (b.ddRead (x : ℝ) rd).hi ∧ (b.ddRead (x : ℝ) rd).hi ≤ 1.001 * x ∧ 0.999 * x ≤ (b.ddRead (x : ℝ) rd).val
      ∧ 2 ^ (-600 : ℤ) ≤ (b.ddRead (x : ℝ) rd).hi := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b h
  have hU := U_val
  have xp : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₀
  set X := b.ddRead (x : ℝ) rd
  have rel : |X.val - x| ≤ 1e-30 * x := by
    refine r₃.trans ?_
    rw [abs_of_pos xp]; gcongr; norm_num
  obtain ⟨v₁, v₂⟩ := abs_le.1 rel
  have Xv : 0 < X.val := by linarith
  have Xh := r₁.hi_near
  rw [abs_of_pos Xv, hU] at Xh
  obtain ⟨w₁, w₂⟩ := abs_le.1 Xh
  have X₁ : 0.999 * x ≤ X.hi := by linarith
  have X₀ : 0 < X.hi := by linarith
  rw [abs_of_pos X₀] at r₂
  refine ⟨r₁, r₂, X₁, by linarith, by linarith, ?_⟩
  have e : (2 : ℝ) ^ (-600 : ℤ) ≤ 2 ^ (-1 : ℤ) * 2 ^ (-256 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f : (2 : ℝ) ^ (-256 : ℤ) = 1 / 2 ^ 256 := by rw [zpow_neg, one_div]; rfl
  rw [f] at e
  refine e.trans (le_trans ?_ X₁)
  norm_num at x₀ ⊢; linarith

/-- The bound `rel·v + tiny` and what an inexact input adds, from below. -/
theorem ddRootBound_ge (b : Build) {rel v : ℝ} (h₁ : 7 / 2 ^ 106 ≤ rel) (hv : 0 ≤ v) :
    0.9999 * (rel * v) + 990 * η ≤ b.ddRootBound rel v := relTiny_ge b 75 (le_trans (by positivity) h₁) hv

set_option maxHeartbeats 1000000 in
/-- **sqrt on the double-double tier**, at 0 and from 2^-256 to 2^400. -/
theorem ddSqrt_result (b : Build) {rel : ℝ} (h₁ : 7 / 2 ^ 106 ≤ rel) {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ (x : ℝ))
    (x₁ : (x : ℝ) ≤ 2 ^ 400) {rd : DdReading} (hrd : rd.Fits x) :
    DdResult (b.ddSqrt (b.ddRead x rd)) (b.ddInputBound rd (b.ddRootBound rel (b.ddSqrt (b.ddRead x rd)).hi)
      (b.ddRead (x : ℝ) rd).hi |if (b.ddRead (x : ℝ) rd).hi = 0 then 0
        else b.rnd ((b.ddSqrt (b.ddRead x rd)).hi / (b.ddRead (x : ℝ) rd).hi)|) √x := by
  have hη := η_pos
  have hU := U_val
  rcases x₀ with rfl | x₀
  · -- at 0 every step is exact
    have z := ddRead_zero b hrd
    rw [z, ddSqrt_zero b z, ite_eq_left rfl, abs_zero]
    have g := ddRootBound_ge b h₁ le_rfl
    rw [mul_zero, mul_zero, zero_add] at g
    have g' := ddInputBound_ge b rd (x := 0) (slope := 0) (bound := b.ddRootBound rel 0) le_rfl (by linarith)
    simp only [mul_zero, abs_zero, add_zero] at g'
    refine ⟨.inl ⟨isDouble_zero, isDouble_zero, by simp⟩, by linarith, ?_⟩
    simp [DD.val]; linarith
  obtain ⟨r₁, r₂, X₁, X₂, X₃, X₄⟩ := ddRead_tiny b hrd x₀
  have xp : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₀
  set X := b.ddRead (x : ℝ) rd
  have X₀ : 0 < X.hi := by linarith
  obtain ⟨o, V₀, e, T₁⟩ := ddSqrt_err b r₁ X₄
  set V := b.ddSqrt X
  rw [ite_eq_right X₀.ne']
  have re₀ : (0 : ℝ) ≤ rd.rel ∧ (rd.rel : ℝ) ≤ 1 / 2 ^ 100 := by
    rcases rd.rel_cases with h | h <;> rw [h] <;> constructor <;> norm_num
  have T₀ := sqrt_pos.2 (by linarith : 0 < X.val)
  have TT := mul_self_sqrt (by linarith : 0 ≤ X.val)
  set T := √X.val
  set ρ := ((rd.rel : ℚ) : ℝ)
  have Xt : X.hi ≤ 1.0021 * (T * T) := by rw [TT]; linarith
  -- the sizes: neither the root nor the slope comes near the least doubles
  have T₂ : T ≤ 2 ^ (201 : ℤ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have v := r₁.val_le
    rw [abs_of_pos X₀, hU] at v
    have e : ((2 : ℝ) ^ (201 : ℤ)) ^ 2 = 2 ^ 400 * 4 := by
      rw [← zpow_natCast, ← zpow_natCast (2 : ℝ) 400, ← zpow_mul, show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      congr 1
    rw [e]
    have : (0 : ℝ) ≤ 2 ^ 400 := by positivity
    generalize (2 : ℝ) ^ 400 = P at *
    linarith [le_abs_self X.val]
  have T₃ : 1 / 2 ^ 129 ≤ T := by
    refine le_sqrt_of_sq_le ?_
    norm_num at x₀ X₃ ⊢; linarith
  have q₀ : 0 < V.hi / X.hi := by positivity
  have q₁ : 0.99 * 2 ^ (-201 : ℤ) ≤ V.hi / X.hi := by
    rw [le_div_iff₀ X₀]
    have e : (2 : ℝ) ^ (-201 : ℤ) * 2 ^ (201 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
    calc _ ≤ 0.99 * (2 : ℝ) ^ (-201 : ℤ) * (1.0021 * (T * 2 ^ (201 : ℤ))) := by gcongr; exact Xt.trans (by gcongr)
      _ = 0.992079 * T * (2 ^ (-201 : ℤ) * 2 ^ (201 : ℤ)) := by ring
      _ ≤ _ := by rw [e]; linarith
  have q₂ := b.rnd_err_normal (x := V.hi / X.hi) (by
    rw [abs_of_pos q₀]
    refine le_trans ?_ q₁
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) * 2 ^ (-201 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have z : (0 : ℝ) < 2 ^ (-201 : ℤ) := by positivity
    have h : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [h] at this; linarith)
  rw [abs_of_pos q₀] at q₂
  obtain ⟨q₃, q₄⟩ := abs_le.1 q₂
  have slope₀ : 0 ≤ b.rnd (V.hi / X.hi) := b.rnd_nonneg q₀.le
  rw [abs_of_nonneg slope₀]
  set s := b.rnd (V.hi / X.hi)
  have VX : V.hi / X.hi * X.hi = V.hi := by field_simp
  have s₁ : 0.9999 * V.hi ≤ X.hi * s := by
    have : X.hi * (0.9999 * (V.hi / X.hi)) ≤ X.hi * s := by gcongr; rw [hU] at q₃; linarith
    linarith
  -- an upper bound of the slope, for the rounding of the sum
  have Vu : V.hi ≤ 1.0001 * T := by
    have a := (abs_le.1 e).2
    have c := o.hi_near
    have v₁ := o.val_le
    rw [abs_of_pos V₀] at v₁
    have c' := (abs_le.1 c).2
    have : |V.val| ≤ 1.00001 * V.hi := by rw [hU] at v₁; linarith
    rw [hU] at *; linarith
  have s₂ : s ≤ 2 ^ 130 := by
    have : V.hi / X.hi ≤ 1.0021 * (1 / T) := by
      rw [div_le_iff₀ X₀, mul_assoc, one_div]
      have : 0.9999 * (T * T) ≤ X.hi := by
        have v := r₁.val_le
        rw [abs_of_pos X₀, hU] at v
        rw [TT]; linarith [le_abs_self X.val]
      calc V.hi ≤ 1.0001 * T := Vu
        _ ≤ 1.0021 * (T⁻¹ * (0.9999 * (T * T))) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have i : 1 / T ≤ 2 ^ 129 := by rw [div_le_iff₀ T₀]; norm_num at T₃ ⊢; linarith
    rw [hU] at q₄
    generalize 1 / T = w at *
    norm_num at i ⊢; linarith
  have V₁ : 1 / 2 ^ 130 ≤ V.hi := by norm_num at T₃ ⊢; linarith
  have ηs := small_facts
  have R₀ : 0 < rel := lt_of_lt_of_le (by positivity) h₁
  have rV : 7 / 2 ^ 106 * V.hi ≤ rel * V.hi := by gcongr
  have g := ddRootBound_ge b h₁ V₀.le
  have small : 500 * η * (1 + s) ≤ b.ddRootBound rel V.hi := by
    have h₁ : 500 * η * (1 + s) ≤ 500 * η * (1 + 2 ^ 130) := by gcongr
    have h₂ : η ≤ 1 / 2 ^ 250 * (1 / 2 ^ 250) := by
      have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
      rw [e, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine h₁.trans (le_trans ?_ (by linarith : 0.9999 * (7 / 2 ^ 106 * V.hi) ≤ b.ddRootBound rel V.hi))
    norm_num at h₂ V₁ ⊢; linarith
  have total := ddInputBound_ge b rd (x := X.hi) slope₀ small
  rw [abs_of_pos X₀] at total
  -- the input's rounding
  have ρV : 0 ≤ ρ * V.hi := mul_nonneg re₀.1 V₀.le
  have mv : |T - √x| ≤ 1.0032 * (ρ * V.hi) := by
    have t := sqrt_nonneg (x : ℝ)
    have e : (T - √x) * (T + √x) = X.val - x := by have := mul_self_sqrt xp.le; linarith [mul_comm T √x]
    have p : |T - √x| * (T + √x) ≤ ρ * X.hi := by
      rw [← abs_of_pos (by linarith : 0 < T + √x), ← abs_mul, e]; exact r₂
    have q : |T - √x| * T ≤ 1.0021 * (ρ * T) * T := by
      calc _ ≤ |T - √x| * (T + √x) := by gcongr; linarith
        _ ≤ ρ * (1.0021 * (T * T)) := p.trans (by gcongr; exact re₀.1)
        _ = _ := by ring
    have := le_of_mul_le_mul_right q T₀
    have : ρ * T ≤ ρ * (1.0001 * V.hi) := by gcongr; exact re₀.1
    linarith
  have ρs : ρ * (0.9999 * V.hi) ≤ ρ * (X.hi * s) := by gcongr; exact re₀.1
  have ρs' : ρ * (X.hi * s) = ρ * X.hi * s := by ring
  rw [ρs'] at ρs
  refine ⟨o, by linarith, ?_⟩
  calc |V.val - √x| = |(V.val - T) + (T - √x)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by rw [UU_val] at e; norm_num at e rV ⊢; linarith

/-- A square whose argument is 0 or far from the least doubles. -/
theorem ddSqr_rel (b : Build) {X : DD ℝ} (o : X.Ok) (n : X = ⟨0, 0⟩ ∨ 2 ^ (-299 : ℤ) ≤ |X.hi|) :
    (b.ddSqr X).Ok ∧ 0 ≤ (b.ddSqr X).hi ∧ |(b.ddSqr X).val - X.val ^ 2| ≤ 6.1 * (U * U) * X.val ^ 2
      ∧ (X ≠ ⟨0, 0⟩ → 2 ^ (-599 : ℤ) ≤ X.val ^ 2) := by
  rcases n with rfl | n
  · have z : b.ddSqr ⟨0, 0⟩ = ⟨0, 0⟩ := by
      simp [Machine.ddSqr, Machine.twoProd, Machine.fastTwoSum, Machine.prod, b.rnd_eq isDouble_zero]
    rw [z]
    exact ⟨⟨isDouble_zero, isDouble_zero, by simp⟩, le_rfl, by simp [DD.val], fun h => absurd rfl h⟩
  have hU := U_val
  have hη := η_pos
  obtain ⟨p₁, p₂⟩ := b.ddSqr_err o
  have h₁ := o.hi_le
  have sq₁ : |X.hi| * |X.hi| ≤ 1.00001 * X.val ^ 2 := by
    have : |X.hi| ≤ 1.000001 * |X.val| := by rw [hU] at h₁; linarith [abs_nonneg X.val]
    calc _ ≤ (1.000001 * |X.val|) * (1.000001 * |X.val|) := by gcongr
      _ = 1.000002000001 * X.val ^ 2 := by rw [← sq_abs X.val]; ring
      _ ≤ _ := by gcongr; norm_num
  have sq₂ : (2 : ℝ) ^ (-598 : ℤ) ≤ |X.hi| * |X.hi| := by
    calc (2 : ℝ) ^ (-598 : ℤ) = 2 ^ (-299 : ℤ) * 2 ^ (-299 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  have low : (2 : ℝ) ^ (-599 : ℤ) ≤ X.val ^ 2 := by
    have e : (2 : ℝ) ^ (-598 : ℤ) = 2 ^ (-599 : ℤ) * 2 := by
      rw [show (-598 : ℤ) = -599 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    have z : (0 : ℝ) < 2 ^ (-599 : ℤ) := by positivity
    rw [e] at sq₂; linarith
  have v₀ : 0 < X.val ^ 2 := lt_of_lt_of_le (by positivity) low
  have ηs : η ≤ 1e-9 * (U * U * X.val ^ 2) := by
    have e : η ≤ 2 ^ (-137 : ℤ) * 2 ^ (-599 : ℤ) := by
      unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have c : (2 : ℝ) ^ (-137 : ℤ) ≤ 1e-9 * (U * U) := by rw [hU]; norm_num
    calc η ≤ 2 ^ (-137 : ℤ) * 2 ^ (-599 : ℤ) := e
      _ ≤ 1e-9 * (U * U) * X.val ^ 2 := by gcongr
      _ = _ := by ring
  have d : |(b.ddSqr X).val - X.val ^ 2| ≤ 6.1 * (U * U) * X.val ^ 2 := by
    rw [sq]; refine p₂.trans ?_
    rw [← sq]
    have : 0 ≤ U * U * X.val ^ 2 := by positivity
    have : U * U * (|X.hi| * |X.hi|) ≤ U * U * (1.00001 * X.val ^ 2) := by gcongr
    linarith
  refine ⟨p₁, ?_, d, fun _ => low⟩
  have a := (abs_le.1 d).1
  have c := (abs_le.1 p₁.hi_near).1
  have pos : 0 < (b.ddSqr X).val := by rw [hU] at a; linarith
  rw [abs_of_pos pos, hU] at c; linarith

set_option maxHeartbeats 1000000 in
/-- **hypot on the double-double tier**, for inputs that are 0 or from 2^-256 to 2^400 in magnitude. -/
theorem ddHypot_result (b : Build) {rel : ℝ} (h₁ : 13 / 2 ^ 106 ≤ rel) {X Y : DD ℝ} (oX : X.Ok) (oY : Y.Ok) {x y rx ry : ℝ}
    (hx : |X.val - x| ≤ rx * |X.hi|) (hy : |Y.val - y| ≤ ry * |Y.hi|) (rx₀ : 0 ≤ rx) (ry₀ : 0 ≤ ry)
    (nx : X = ⟨0, 0⟩ ∨ 2 ^ (-299 : ℤ) ≤ |X.hi|) (ny : Y = ⟨0, 0⟩ ∨ 2 ^ (-299 : ℤ) ≤ |Y.hi|) :
    DdResult (b.ddHypot X Y) (b.ddHypotBound rel rx ry X.hi Y.hi (b.ddHypot X Y).hi) √(x ^ 2 + y ^ 2) := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  have R₀ : 0 < rel := lt_of_lt_of_le (by positivity) h₁
  -- the value against the root of the squares read
  have main : (b.ddHypot X Y).Ok ∧ 0 ≤ (b.ddHypot X Y).hi
      ∧ |(b.ddHypot X Y).val - √(X.val ^ 2 + Y.val ^ 2)| ≤ 10 * (U * U) * (b.ddHypot X Y).hi := by
    by_cases h₀ : X = ⟨0, 0⟩ ∧ Y = ⟨0, 0⟩
    · obtain ⟨rfl, rfl⟩ := h₀
      have z : b.ddHypot ⟨0, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ := by
        unfold Machine.ddHypot
        refine ddSqrt_zero b ?_
        simp [Machine.ddSqr, Machine.ddAdd, Machine.twoProd, Machine.twoSum, Machine.fastTwoSum, Machine.prod,
          b.rnd_eq isDouble_zero]
      rw [z]
      exact ⟨⟨isDouble_zero, isDouble_zero, by simp⟩, le_rfl, by simp [DD.val]⟩
    obtain ⟨p₁, p₂, p₃, p₄⟩ := ddSqr_rel b oX nx
    obtain ⟨q₁, q₂, q₃, q₄⟩ := ddSqr_rel b oY ny
    have t₁ : (2 : ℝ) ^ (-599 : ℤ) ≤ X.val ^ 2 + Y.val ^ 2 := by
      by_cases hX : X = ⟨0, 0⟩
      · have hY : Y ≠ ⟨0, 0⟩ := fun h => h₀ ⟨hX, h⟩
        linarith [q₄ hY, sq_nonneg X.val]
      · linarith [p₄ hX, sq_nonneg Y.val]
    have X₀ := sq_nonneg X.val
    have Y₀ := sq_nonneg Y.val
    obtain ⟨u₁, u₂⟩ := b.ddAdd_err p₁ q₁ (by
      rw [abs_of_nonneg p₂, abs_of_nonneg q₂, abs_of_nonneg (by linarith)]; linarith [Build.slack_pos])
    rw [abs_of_nonneg p₂, abs_of_nonneg q₂] at u₂
    unfold Machine.ddHypot
    set A := b.ddSqr X
    set B := b.ddSqr Y
    set u := b.ddAdd A B
    set t := X.val ^ 2 + Y.val ^ 2 with ht
    have tp : 0 < t := lt_of_lt_of_le (by positivity) t₁
    have hi : ∀ {Z : DD ℝ} {z : ℝ}, Z.Ok → 0 ≤ z → |Z.val - z| ≤ 6.1 * (U * U) * z → Z.hi ≤ 1.00001 * z := fun {Z z} o z₀ h => by
      have a := (abs_le.1 h).2
      have c := o.hi_le
      have d := le_abs_self Z.hi
      have e : |Z.val| ≤ 1.000001 * z := by
        calc |Z.val| = |z + (Z.val - z)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by rw [abs_of_nonneg z₀]; rw [hU] at h; linarith
      rw [hU] at c; linarith
    have a₁ := hi p₁ X₀ p₃
    have a₂ := hi q₁ Y₀ q₃
    have ut : |u.val - t| ≤ 9.2 * (U * U) * t := by
      calc |u.val - t| = |(u.val - (A.val + B.val)) + (A.val - X.val ^ 2) + (B.val - Y.val ^ 2)| := by rw [ht]; congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by
          have : U * U * (A.hi + B.hi) ≤ U * U * (1.00001 * t) := by gcongr; linarith
          have : 0 ≤ U * U * t := by positivity
          linarith
    have uh : 2 ^ (-600 : ℤ) ≤ u.hi := by
      have a := (abs_le.1 ut).1
      have pos : 0 < u.val := by rw [hU] at a; linarith
      have c := (abs_le.1 u₁.hi_near).1
      rw [abs_of_pos pos] at c
      have e : (2 : ℝ) ^ (-599 : ℤ) = 2 ^ (-600 : ℤ) * 2 := by
        rw [show (-599 : ℤ) = -600 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
      rw [e] at t₁
      rw [hU] at a c; linarith
    obtain ⟨o, v₀, e₁, e₂⟩ := ddSqrt_err b u₁ uh
    have near := sqrt_near tp ut (by rw [hU]; norm_num)
    set v := b.ddSqrt u
    have T₀ := sqrt_nonneg t
    have T₁ : √t ≤ 1.0003 * v.hi := by
      have := (abs_le.1 near).1
      rw [hU] at this; linarith
    refine ⟨o, v₀.le, ?_⟩
    calc |v.val - √t| = |(v.val - √u.val) + (√u.val - √t)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        have : U * U * √t ≤ U * U * (1.0003 * v.hi) := by gcongr
        have : 0 ≤ U * U * v.hi := by positivity
        linarith
  obtain ⟨o, v₀, e⟩ := main
  set v := b.ddHypot X Y
  -- the inputs' roundings, and the bound
  have mv := hypot_move X.val Y.val x y
  have i₁ : 0 ≤ rx * |X.hi| := by positivity
  have i₂ : 0 ≤ ry * |Y.hi| := by positivity
  have g := relTiny_ge b 75 R₀.le v₀
  have g₀ : 0 ≤ b.ddRootBound rel v.hi := by unfold Machine.ddRootBound; linarith [mul_nonneg R₀.le v₀]
  change _ ≤ b.ddRootBound rel v.hi at g
  unfold Machine.ddHypotBound
  have p₀ : ∀ {n x y}, 0 ≤ x → 0 ≤ y → 0 ≤ b.prod n x y := fun {n x y} hx hy => by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  have a₁ := prod_ge b 73 rx₀ (abs_nonneg X.hi)
  have a₂ := prod_ge b 74 ry₀ (abs_nonneg Y.hi)
  have s₀ := add_nonneg (p₀ (n := 73) rx₀ (abs_nonneg X.hi)) (p₀ (n := 74) ry₀ (abs_nonneg Y.hi))
  have a₃ := rnd_ge b s₀
  have s₁ := b.rnd_nonneg s₀
  have g₃ := rnd_ge b (add_nonneg g₀ s₁)
  have g₄ := b.rnd_nonneg (add_nonneg g₀ s₁)
  have rv : 13 / 2 ^ 106 * v.hi ≤ rel * v.hi := by gcongr
  refine ⟨o, g₄, ?_⟩
  calc |v.val - √(x ^ 2 + y ^ 2)| = |(v.val - √(X.val ^ 2 + Y.val ^ 2)) + (√(X.val ^ 2 + Y.val ^ 2) - √(x ^ 2 + y ^ 2))| := by
        congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by rw [UU_val] at e; rw [U_val] at a₁ a₂ a₃ g₃; norm_num at e rv ⊢; linarith

end Libq
