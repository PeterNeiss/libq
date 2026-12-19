module

public import Libq.InvHyp
public import Libq.SqrtCall

/-!
# The double tier's results of asinh, acosh and atanh

The kernels' values with the bounds of `fp_attempt` (include/q/math/detail/tiers.hpp), which add the input's rounding times
the slope. Next to 1 that is only the first order of what the input moves acosh and atanh by: a reading is within half of
what the bound counts, which covers the rest of acosh; for atanh a result that decides lies far enough from its pole.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The slopes -/

theorem arsinh_move (x y : ℝ) : |arsinh x - arsinh y| ≤ |x - y| := by
  have one : ∀ {x y : ℝ}, y ≤ x → arsinh x - arsinh y ≤ x - y ∧ arsinh y ≤ arsinh x := fun {x y} h => by
    have m : arsinh y ≤ arsinh x := arsinh_le_arsinh.2 h
    have := sinh_sub_id_strictMono.monotone m
    simp only [sinh_arsinh] at this
    exact ⟨by linarith, m⟩
  rcases le_total y x with h | h
  · obtain ⟨h₁, h₂⟩ := one h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h₁
  · obtain ⟨h₁, h₂⟩ := one h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- acosh moves by at most twice its first order, and by that alone where the input's error is far below X − 1. -/
theorem arcosh_move {X x D : ℝ} (hX : 1 < X) (hx : 1 ≤ x) (hD : |X - x| ≤ D) (small : 2100 * D ≤ √(X ^ 2 - 1)) :
    |arcosh X - arcosh x| ≤ 2.01 * D / √(X ^ 2 - 1) ∧ (D ≤ 1e-6 * (X - 1) → |arcosh X - arcosh x| ≤ 1.01 * D / √(X ^ 2 - 1)) := by
  have rX : 0 < X ^ 2 - 1 := by nlinarith
  have rx : 0 ≤ x ^ 2 - 1 := by nlinarith
  have S₀ : 0 < √(X ^ 2 - 1) := sqrt_pos.2 rX
  have s₀ : 0 ≤ √(x ^ 2 - 1) := sqrt_nonneg _
  have SS := mul_self_sqrt rX.le
  have ss := mul_self_sqrt rx
  unfold arcosh
  set S := √(X ^ 2 - 1)
  set s := √(x ^ 2 - 1)
  have D₀ : 0 ≤ D := (abs_nonneg _).trans hD
  obtain ⟨d₁, d₂⟩ := abs_le.1 hD
  have E₀ : 0 < X + S := by linarith
  have e₀ : 0 < x + s := by linarith
  have diff : |S - s| * (S + s) ≤ D * (X + x) := by
    have e : (S - s) * (S + s) = (X - x) * (X + x) := by linear_combination SS - ss
    rw [← abs_of_pos (by linarith : 0 < S + s), ← abs_mul, e, abs_mul, abs_of_pos (by linarith : 0 < X + x)]
    gcongr
  -- from a bound of the arguments' difference to the logarithms'
  have fin : ∀ {k : ℝ}, k ≤ 2.0001 → |(x + s) - (X + S)| ≤ k * (D / S) * (X + S) → 0 ≤ k →
      |log (X + S) - log (x + s)| ≤ 1.0011 * k * (D / S) := fun {k} hk h k₀ => by
    set δ := ((x + s) - (X + S)) / (X + S) with hδ
    have DS : D / S ≤ 1 / 2100 := by rw [div_le_iff₀ S₀]; linarith
    have DS₀ : 0 ≤ D / S := by positivity
    have d : |δ| ≤ k * (D / S) := by rw [hδ, abs_div, abs_of_pos E₀, div_le_iff₀ E₀]; exact h
    have e : log (X + S) - log (x + s) = -log (1 + δ) := by
      have : 1 + δ = (x + s) / (X + S) := by rw [hδ]; field_simp; ring
      rw [this, log_div e₀.ne' E₀.ne']; ring
    rw [e, abs_neg]
    refine (abs_log_le (d.trans ?_)).trans (by linarith)
    calc k * (D / S) ≤ 2.0001 * (1 / 2100) := by gcongr
      _ ≤ _ := by norm_num
  have tri : |(x + s) - (X + S)| ≤ D + |S - s| := by
    calc _ = |-(X - x) + -(S - s)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg, abs_neg]; linarith
  constructor
  · have h : |S - s| ≤ D * (X + x) / S := by
      rw [le_div_iff₀ S₀]; refine le_trans ?_ diff; gcongr; linarith
    refine (fin (k := 2) (by norm_num) (tri.trans ?_) (by norm_num)).trans ?_
    · have : D + D * (X + x) / S = D / S * (S + (X + x)) := by field_simp
      calc D + |S - s| ≤ D / S * (S + (X + x)) := by rw [← this]; linarith
        _ ≤ D / S * (2 * (X + S)) := by gcongr; linarith
        _ = _ := by ring
    · have : 0 ≤ D / S := by positivity
      have : 2.01 * D / S = 2.01 * (D / S) := by ring
      linarith
  · intro near
    have low : 0.999 * S ≤ s := by
      refine le_sqrt_of_sq_le ?_
      have h₁ : (0.999 * S) ^ 2 = 0.998001 * (X ^ 2 - 1) := by rw [mul_pow, sq S, SS]; norm_num
      have h₂ : D * (2 * X) ≤ 1e-6 * (X - 1) * (2 * X) := by gcongr
      rw [h₁]; nlinarith
    have h : |S - s| ≤ D * (X + x) / (1.999 * S) := by
      rw [le_div_iff₀ (by positivity)]; refine le_trans ?_ diff; gcongr; linarith
    refine (fin (k := 1.001) (by norm_num) (tri.trans ?_) (by norm_num)).trans ?_
    · have : D + D * (X + x) / (1.999 * S) = D / S * (S + (X + x) / 1.999) := by field_simp
      calc D + |S - s| ≤ D / S * (S + (X + x) / 1.999) := by rw [← this]; linarith
        _ ≤ D / S * (1.001 * (X + S)) := by
          gcongr
          have : (X + x) / 1.999 ≤ 1.001 * X := by rw [div_le_iff₀ (by norm_num)]; linarith
          linarith
        _ = _ := by ring
    · have : 0 ≤ D / S := by positivity
      have : 1.01 * D / S = 1.01 * (D / S) := by ring
      linarith

/-- atanh's move, where the input's error is a part `κ` of the distance to the pole. -/
theorem artanh_move {X x D κ : ℝ} (hX : |X| < 1) (hx : |x| < 1) (hD : |X - x| ≤ D) (small : D ≤ 1 / 1000) (hκ : D ≤ κ * (1 - |X|))
    (κ₁ : κ < 1) : |artanh X - artanh x| ≤ 1 / 2 * (D / (1 - |X|) / (1 - κ) + 1.0011 * D / (1 + |X|)) := by
  have main : ∀ {X x : ℝ}, 0 ≤ X → X < 1 → |x| < 1 → |X - x| ≤ D → D ≤ κ * (1 - X) →
      |artanh X - artanh x| ≤ 1 / 2 * (D / (1 - X) / (1 - κ) + 1.0011 * D / (1 + X)) := fun {X x} X₀ X₁ hx hD hκ => by
    obtain ⟨x₀, x₁⟩ := abs_lt.1 hx
    have D₀ : 0 ≤ D := (abs_nonneg _).trans hD
    have p₀ : 0 < 1 - X := by linarith
    have κ₀ : 0 < 1 - κ := by linarith
    rw [artanh_eq_half_log ⟨by linarith, X₁.le⟩, artanh_eq_half_log ⟨x₀.le, x₁.le⟩,
      log_div (by linarith) p₀.ne', log_div (by linarith) (by linarith)]
    -- the pole's side
    have near : |log (1 - x) - log (1 - X)| ≤ D / (1 - X) / (1 - κ) := by
      set t := (X - x) / (1 - X) with ht
      have e : log (1 - x) - log (1 - X) = log (1 + t) := by
        rw [← log_div (by linarith) p₀.ne']; congr 1; rw [ht]; field_simp; ring
      have t₁ : |t| ≤ D / (1 - X) := by rw [ht, abs_div, abs_of_pos p₀]; gcongr
      have t₂ : D / (1 - X) ≤ κ := by rw [div_le_iff₀ p₀]; exact hκ
      obtain ⟨a, c⟩ := abs_le.1 t₁
      have w : 0 < 1 + t := by linarith
      have u := log_le_sub_one_of_pos w
      have l := one_sub_inv_le_log_of_pos w
      have T₀ : 0 ≤ D / (1 - X) := by positivity
      have T₁ : D / (1 - X) ≤ D / (1 - X) / (1 - κ) := by rw [le_div_iff₀ κ₀]; nlinarith
      rw [e, abs_le]
      constructor
      · have : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
        rw [this] at l
        refine le_trans ?_ l
        rw [neg_le_iff_add_nonneg, ← neg_le_iff_add_nonneg', ← neg_div, div_le_div_iff₀ w κ₀]
        nlinarith
      · linarith
    -- the other side
    have far : |log (1 + X) - log (1 + x)| ≤ 1.0011 * D / (1 + X) := by
      set t := (x - X) / (1 + X) with ht
      have e : log (1 + X) - log (1 + x) = -log (1 + t) := by
        have : 1 + t = (1 + x) / (1 + X) := by rw [ht]; field_simp; ring
        rw [this, log_div (by linarith) (by linarith)]; ring
      have t₁ : |t| ≤ D / (1 + X) := by rw [ht, abs_div, abs_of_pos (by linarith : 0 < 1 + X), abs_sub_comm]; gcongr
      have t₂ : D / (1 + X) ≤ D := div_le_self D₀ (by linarith)
      rw [e, abs_neg]
      refine (abs_log_le (t₁.trans (t₂.trans small))).trans ?_
      have : 1.0011 * D / (1 + X) = 1.0011 * (D / (1 + X)) := by ring
      linarith
    have e : 1 / 2 * (log (1 + X) - log (1 - X)) - 1 / 2 * (log (1 + x) - log (1 - x))
        = 1 / 2 * ((log (1 + X) - log (1 + x)) + (log (1 - x) - log (1 - X))) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    exact (abs_add_le _ _).trans (by linarith)
  rcases le_total 0 X with h | h
  · rw [abs_of_nonneg h] at *; exact main h hX hx hD hκ
  · rw [abs_of_nonpos h] at *
    have := main (X := -X) (x := -x) (by linarith) hX (by rwa [abs_neg]) (by rw [← abs_neg]; convert hD using 2; ring) hκ
    rw [artanh_neg', artanh_neg', ← abs_neg] at this
    convert this using 2; ring

/-! ## The code's values and bounds -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

/-- A result with the sign of `x`. -/
def signed (x m : α) : α := if x < 0 then -m else m

/-- The values: `sharp` past the target of the plain forms. -/
def asinhMag (sharp : Bool) (N : ℕ) (a : α) : α := if sharp then b.asinhSharp a else b.asinhPlain N a
def acoshValue (sharp : Bool) (N : ℕ) (x : α) : α := if sharp then b.acoshSharp x else b.acoshPlain N x
/-- Their bounds, with the constants of the sharp form (`RelS`) and of the plain one. -/
def asinhBound (sharp : Bool) (RelS Rel Abs m : α) : α := if sharp then b.expBound RelS m else b.logAbsBound Rel Abs m
def acoshFpBound (sharp : Bool) (RelS Rel Abs C x v : α) : α :=
  if sharp then b.expBound RelS v else b.acoshBound Rel Abs C v (b.acoshRoot x)
/-- `K::slope`. -/
def acoshSlope (x : α) : α := b.rnd (1 / b.root (b.rnd (b.rnd (x - 1) * b.rnd (x + 1))))
def atanhSlope (x : α) : α := b.rnd (1 / b.rnd (b.rnd (1 - x) * b.rnd (1 + x)))
end Machine

/-- The sizes of `log_k` at the output's target, and its constants. -/
structure AHypSize extends LogSize where
  sharp : Bool
  AhRel : ℝ
  AsinhAbs : ℝ
  AcoshAbs : ℝ
  AcoshRoot : ℝ
  AtanhAbs : ℝ
  AsinhRel : ℝ
  AcoshRel : ℝ
  hAh : ((logRel N : ℚ) : ℝ) + U ≤ 1.001 * AhRel
  hTop : AhRel ≤ 1 / 100 ∧ Rel ≤ 1 / 100
  hAsinhAbs : 2.5 * U ≤ AsinhAbs
  hAcoshAbs : 2 * U ≤ AcoshAbs
  hAcoshRoot : 2 * U ≤ AcoshRoot
  hAtanhAbs : 1.5 * U ≤ AtanhAbs
  hAsinhRel : 2 * ((hlRel : ℚ) : ℝ) + 5.41 * U ≤ 1.0001 * AsinhRel
  hAcoshRel : 2 * ((hlRel : ℚ) : ℝ) + 6.02 * U ≤ 1.0001 * AcoshRel

theorem tiny_eq : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl

/-- A bound whose value may lie a few last bits below 0, from below. -/
theorem logAbsBound_ge (b : Build) {R A v : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1 / 100) (hA : U ≤ A) (hv : |v| ≤ v + 20 * U) :
    2 ^ (-500 : ℤ) ≤ b.logAbsBound R A v ∧ 0.9999 * (R * v + A) ≤ b.logAbsBound R A v := by
  have hη := η_pos; have U₀ := U_pos; have hη' := Build.η_le_U
  have e := tiny_eq
  have p := (abs_le.1 (b.prod_err 80 R v)).1
  have Rv : |R * v| ≤ R * v + 0.2 * U := by
    rw [abs_mul, abs_of_nonneg hR]
    have : R * |v| ≤ R * (v + 20 * U) := by gcongr
    have : R * (20 * U) ≤ 1 / 100 * (20 * U) := by gcongr
    linarith
  have low : -(0.1 * U) ≤ R * v := by have := neg_abs_le (R * v); linarith
  unfold Machine.logAbsBound
  set P := b.prod 80 R v
  have UR : U * |R * v| ≤ U * (R * v + 0.2 * U) := by gcongr
  have hU := U_val
  have P₀ : 0 ≤ P + A := by rw [U_val] at *; linarith
  have r := rnd_ge b P₀
  have r₀ := b.rnd_nonneg P₀
  set Q := b.rnd (P + A)
  rw [e]
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · have s := rnd_ge b (by linarith : 0 ≤ Q + 2 ^ (-500 : ℤ))
    generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
    rw [U_val] at *; linarith

theorem acoshBound_ge (b : Build) {R A C v s : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1 / 100) (hA : U ≤ A) (hC : 0 ≤ C) (hs : 0 < s)
    (hv : |v| ≤ v + 20 * U) :
    2 ^ (-500 : ℤ) ≤ b.acoshBound R A C v s ∧ 0.9999 * (R * v + A + C / s) ≤ b.acoshBound R A C v s := by
  have hη := η_pos; have U₀ := U_pos; have hη' := Build.η_le_U
  have e := tiny_eq
  have p := (abs_le.1 (b.prod_err 81 R v)).1
  have Rv : |R * v| ≤ R * v + 0.2 * U := by
    rw [abs_mul, abs_of_nonneg hR]
    have : R * |v| ≤ R * (v + 20 * U) := by gcongr
    have : R * (20 * U) ≤ 1 / 100 * (20 * U) := by gcongr
    linarith
  have low : -(0.1 * U) ≤ R * v := by have := neg_abs_le (R * v); linarith
  have c₀ : 0 ≤ C / s := by positivity
  unfold Machine.acoshBound
  set P := b.prod 81 R v
  have UR : U * |R * v| ≤ U * (R * v + 0.2 * U) := by gcongr
  have hU := U_val
  have P₀ : 0 ≤ P + A := by rw [U_val] at *; linarith
  have r := rnd_ge b P₀
  have r₀ := b.rnd_nonneg P₀
  set Q := b.rnd (P + A)
  have c := rnd_ge b c₀
  have c₁ := b.rnd_nonneg c₀
  set K := b.rnd (C / s)
  have q := rnd_ge b (by linarith : 0 ≤ Q + K)
  have q₀ := b.rnd_nonneg (by linarith : 0 ≤ Q + K)
  set Z := b.rnd (Q + K)
  rw [e]
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · have z := rnd_ge b (by linarith : 0 ≤ Z + 2 ^ (-500 : ℤ))
    generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
    generalize C / s = c at *
    rw [U_val] at *; linarith

theorem logRel_ge {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) : 5 * U ≤ ((logRel N : ℚ) : ℝ) := by
  obtain ⟨a, -, -⟩ := logRel_facts h₁ h₂
  have d := (atanhFit_facts h₁ h₂).2.1
  have z : (5 * u : ℚ) ≤ u + 2 * u / (1 - zLog) + 2 * u + 3 / 2 ^ 86 := by decide +kernel
  have h : (5 * u : ℚ) ≤ logRel N := by unfold logRel; linarith
  have h : ((5 * u : ℚ) : ℝ) ≤ ((logRel N : ℚ) : ℝ) := by exact_mod_cast h
  rw [Rat.cast_mul, u_cast] at h; push_cast at h; exact h

theorem log1p_zero (b : Build) : b.log1p 0 0 = 0 := by
  have z := b.rnd_eq isDouble_zero
  have o := b.rnd_eq isDouble_one
  have t₀ : b.twoSum 0 0 = ⟨0, 0⟩ := by simp [Machine.twoSum, z]
  have t₁ : b.twoSum 1 0 = ⟨1, 0⟩ := by simp [Machine.twoSum, z, o]
  have le : logExp (1 : ℝ) = 0 := by
    unfold logExp
    have : ((sqrtHalf : ℚ) : ℝ) = 6369051672525773 / 9007199254740992 := by norm_num [sqrtHalf]
    dsimp only
    rw [this, Int.log_one_right]
    norm_num
  have lm : logMant (1 : ℝ) = 1 := by unfold logMant; rw [le]; norm_num
  have sp : b.logSplit 1 = (0, 0) := by simp [Machine.logSplit, z]
  have hl : b.logHL 1 = ⟨0, 0⟩ := by
    unfold Machine.logHL; rw [lm, sp, le]; dsimp only
    simp [Machine.prod, z, t₀, Machine.fastTwoSum]
  unfold Machine.log1p
  rw [t₁]; dsimp only; rw [hl]; simp [z]

/-- What the tiers read, as doubles within four roundings. -/
theorem reading_near4 (b : Build) {x : ℚ} {rd : Reading} (h : rd.Fits x) : |rd.double b x - x| ≤ 4.01 * U * |rd.double b x| := by
  cases rd with
  | exact => change |(x : ℝ) - x| ≤ _; rw [sub_self, abs_zero]; have := U_pos; positivity
  | index p q j =>
    obtain ⟨p₀, q₀, -, q₁, e⟩ := h
    have near := inputDouble_err4 b p₀ q₀ q₁ j
    have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
    rw [← e'] at near; exact near

/-! ## asinh -/

noncomputable def asinhFpValue (b : Build) (size : AHypSize) (x : ℚ) (rd : Reading) : ℝ :=
  Machine.signed (rd.double b x) (b.asinhMag size.sharp size.N |rd.double b x|)
noncomputable def asinhFpBound (b : Build) (size : AHypSize) (x : ℚ) (rd : Reading) : ℝ :=
  b.fpInputBound rd (b.asinhBound size.sharp size.AsinhRel size.AhRel size.AsinhAbs (b.asinhMag size.sharp size.N |rd.double b x|))
    (rd.double b x) 1

/-- The sign does not matter to an odd function's error. -/
theorem signed_err {f : ℝ → ℝ} (odd : ∀ x, f (-x) = -f x) (X m : ℝ) :
    |Machine.signed X m - f X| = |m - f (|X|)| ∧ |Machine.signed X m| = |m| := by
  unfold Machine.signed
  split_ifs with h
  · rw [abs_of_neg h, odd, abs_neg]; exact ⟨by rw [← abs_neg]; congr 1; ring, rfl⟩
  · rw [abs_of_nonneg (not_lt.1 h)]; exact ⟨rfl, rfl⟩

theorem signed_double {X m : ℝ} (h : IsDouble m) : IsDouble (Machine.signed X m) := by
  unfold Machine.signed; split_ifs; exacts [h.neg, h]

theorem log1p_double (b : Build) (uh ul : ℝ) : IsDouble (b.log1p uh ul) := b.rnd_double _

/-- **asinh on the double tier.** -/
theorem asinh_result (b : Build) (size : AHypSize) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) (x₀ : x = 0 ∨ 1 / 2 ^ 64 ≤ |(x : ℝ)|)
    (x₁ : |(x : ℝ)| ≤ 2 ^ 64) : KernelResult (asinhFpValue b size x rd) (asinhFpBound b size x rd) (arsinh x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have hη' := Build.η_le_U
  have ηs := small_facts
  obtain ⟨Xd, near, r₀, r₁⟩ := reading_near b hrd
  have sz := reading_size b hrd x₀
  unfold asinhFpValue asinhFpBound
  set X := rd.double b x with hX
  have X₀ := abs_nonneg X
  have Xb : |X| ≤ 2 ^ 100 := by
    have : |X| ≤ |(x : ℝ)| + |X - x| := by
      calc |X| = |(x : ℝ) + (X - x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have : ((rd.rel : ℚ) : ℝ) * |X| ≤ 1 / 2 ^ 50 * |X| := by gcongr
    norm_num at this x₁ ⊢; linarith
  have big : |X| = 0 ∨ 1 / 2 ^ 100 ≤ |X| := sz.imp (fun h => by rw [h, abs_zero]) (fun h => le_trans (by norm_num) h)
  set m := b.asinhMag size.sharp size.N |X| with hm
  obtain ⟨se, sa⟩ := signed_err arsinh_neg X m
  have A₀ : 0 ≤ arsinh |X| := arsinh_nonneg_iff.2 X₀
  -- the kernel
  have K : IsDouble m ∧ IsDouble (b.asinhBound size.sharp size.AsinhRel size.AhRel size.AsinhAbs m)
      ∧ 2 ^ (-500 : ℤ) ≤ b.asinhBound size.sharp size.AsinhRel size.AhRel size.AsinhAbs m
      ∧ U * |m| ≤ b.asinhBound size.sharp size.AsinhRel size.AhRel size.AsinhAbs m
      ∧ |m - arsinh (|X|)| ≤ 1.187 * b.asinhBound size.sharp size.AsinhRel size.AhRel size.AsinhAbs m := by
    rw [hm]
    cases hs : size.sharp with
    | true =>
      simp only [Machine.asinhMag, Machine.asinhBound, ite_true]
      obtain ⟨R₀, R₁⟩ := hlRel_bounds
      have e := asinhSharp_err b Xd.abs big Xb
      have hR := size.hAsinhRel
      have md : IsDouble (b.asinhSharp |X|) := log1p_double b _ _
      -- the value is at least 0
      have m₀ : 0 ≤ b.asinhSharp |X| := by
        rcases big with h | h
        · rw [h]
          have z : b.rnd (b.rnd (0 * 0) / b.rnd (1 + b.root (b.rnd (0 * 0 + 1)))) = 0 := by simp [b.rnd_eq isDouble_zero]
          have t : b.twoSum 0 0 = ⟨0, 0⟩ := by simp [Machine.twoSum, b.rnd_eq isDouble_zero]
          unfold Machine.asinhSharp; dsimp only; rw [z, t]; exact (log1p_zero b).ge
        · have l : 1 / 2 ^ 102 ≤ arsinh |X| := by
            have h₁ : log (1 + 1 / 2 ^ 100) ≤ arsinh |X| := by
              unfold arsinh
              have : 1 ≤ √(1 + |X| ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg |X|])
              exact log_le_log (by positivity) (by linarith)
            have h₂ := one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / 2 ^ 100)
            refine le_trans ?_ (h₂.trans h₁)
            norm_num
          have := (abs_le.1 e).1
          have small : (2.11 * ((hlRel : ℚ) : ℝ) + 6.2 * U) * arsinh |X| ≤ 1e-9 * arsinh |X| := by
            gcongr; rw [U_val] at *; linarith
          norm_num at l ηs; linarith
      set m := b.asinhSharp |X|
      have Rp : 5 * U ≤ size.AsinhRel := by linarith
      obtain ⟨B₁, B₂⟩ := expBound_ge b (by linarith : 0 ≤ size.AsinhRel) m₀
      have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
      have tη : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have Um : 5 * (U * m) ≤ size.AsinhRel * m := by rw [← mul_assoc]; gcongr
      have Um₀ : 0 ≤ U * m := by positivity
      refine ⟨md, b.rnd_double _, B₁, by rw [abs_of_nonneg m₀]; linarith, ?_⟩
      -- the result against the value
      have Am : arsinh |X| ≤ 1.00001 * m + 101 * η := by
        have := (abs_le.1 e).1
        have small : (2.11 * ((hlRel : ℚ) : ℝ) + 6.2 * U) * arsinh |X| ≤ 1e-9 * arsinh |X| := by
          gcongr; rw [U_val] at *; linarith
        linarith
      set R := ((hlRel : ℚ) : ℝ)
      have s₁ : (2.11 * R + 6.2 * U) * arsinh |X| ≤ (2.11 * R + 6.2 * U) * (1.00001 * m + 101 * η) := by gcongr
      have s₂ : (2.11 * R + 6.2 * U) * η ≤ 1 * η := by gcongr; rw [U_val] at *; linarith
      have s₃ : (2 * R + 5.41 * U) * m ≤ 1.0001 * size.AsinhRel * m := by gcongr
      have Rm : 0 ≤ R * m := by positivity
      generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
      linarith
    | false =>
      simp only [Machine.asinhMag, Machine.asinhBound, Bool.false_eq_true, ite_false]
      have e := asinhPlain_err b size.h₁ size.h₂ Xd.abs X₀ Xb
      obtain ⟨L₀, L₁⟩ := logRel_bounds size.h₁ size.h₂
      have L₂ := logRel_ge size.h₁ size.h₂
      have hR := size.hAh; have hA := size.hAsinhAbs; have hT := size.hTop.1
      have md : IsDouble (b.asinhPlain size.N |X|) := by
        unfold Machine.asinhPlain; split_ifs; exacts [logValue_double b _ _, b.rnd_double _]
      set m := b.asinhPlain size.N |X|
      set L := ((logRel size.N : ℚ) : ℝ)
      have m₀ := abs_nonneg m
      have small : (1.1701 * L + U) * |m| ≤ 0.001 * |m| := by gcongr; rw [hU]; linarith
      have pos : |m| ≤ m + 20 * U := by
        have := (abs_le.1 e).1
        rcases le_total 0 m with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h] at *; rw [U_val] at *; linarith
      obtain ⟨B₁, B₂⟩ := logAbsBound_ge b (by linarith : 0 ≤ size.AhRel) hT (by linarith : U ≤ size.AsinhAbs) pos
      have s₁ : (L + U) * |m| ≤ 1.001 * size.AhRel * |m| := by gcongr
      have s₂ : 5 * U * |m| ≤ L * |m| := by gcongr
      have s₃ : size.AhRel * |m| ≤ 1 / 100 * |m| := by gcongr
      have Um₀ : 0 ≤ U * |m| := by positivity
      refine ⟨md, b.rnd_double _, B₁, ?_, e.trans ?_⟩
      all_goals
        rcases le_total 0 m with h | h
        · rw [abs_of_nonneg h] at *; rw [U_val] at *; linarith
        · rw [abs_of_nonpos h] at *; rw [U_val] at *; linarith
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := K
  refine fp_result b (f := arsinh) hrd (signed_double k₁) k₂ k₃ (by rw [sa]; exact k₄) zero_le_one ?_ (by rw [se]; exact k₅) (fun n => ?_)
  · have : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [mul_one]; linarith
  · have B₀ : 0 ≤ b.asinhBound size.sharp size.AsinhRel size.AhRel size.AsinhAbs m := le_trans (by positivity) k₃
    have p : 0 ≤ 1 / 2 ^ 50 * |X| := by positivity
    refine (arsinh_move _ _).trans (n.trans ?_)
    rw [mul_one]; linarith

/-! ## acosh -/

theorem acoshSlope_near (b : Build) {X : ℝ} (hX : IsDouble X) (h : 1 < X) (h' : X ≤ 2 ^ 100) : Rel (b.acoshSlope X) (1 / √(X ^ 2 - 1)) 4 := by
  have X₁ := hX.past_one h
  have U₀ := U_pos
  have p₀ : 2 * U ≤ X - 1 := by linarith
  have lu : (1 : ℝ) / 2 ^ 250 ≤ U := by rw [U_val]; norm_num
  have p := (Rel.refl (by linarith : 0 < X - 1)).rnd b (by norm_num) (low_900 (by linarith))
  have q := (Rel.refl (by linarith : 0 < X + 1)).rnd b (by norm_num) (low_900 (low_one (by linarith)))
  have e : (X - 1) * (X + 1) = X ^ 2 - 1 := by ring
  have big : 1 / 2 ^ 250 ≤ (X - 1) * (X + 1) := by nlinarith
  have r := ((p.mul q (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 big)).root b (by norm_num) (low_1800 big)
  rw [e] at r
  have S₀ : 0 < √(X ^ 2 - 1) := r.pos
  have top : √(X ^ 2 - 1) ≤ 2 ^ 100 := sqrt_le_iff.2 ⟨by positivity, by
    have : X ^ 2 ≤ (2 ^ 100) ^ 2 := by gcongr
    linarith⟩
  exact (((Rel.refl one_pos).div r (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 (by
    gcongr; exact top.trans (by norm_num)))).mono (by norm_num)

/-- The plain form adds logarithms of arguments from 1 on. -/
theorem acoshPlain_nonneg (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {X : ℝ} (hX : IsDouble X) (h : 1 ≤ X) :
    |b.acoshPlain N X| ≤ b.acoshPlain N X + 30 * η := by
  have hη := η_pos; have hU := U_val
  have s₀ : 0 ≤ b.acoshRoot X := by unfold Machine.acoshRoot; rw [b.root_eq]; exact b.rnd_nonneg (sqrt_nonneg _)
  have n₁ := logValue_nonneg b h₁ h₂ hX h
  have n₂ := logValue_nonneg b h₁ h₂ (b.rnd_double (1 + b.acoshRoot X)) (rnd_ge_one b (by linarith))
  have r := (b.sum_err (logValue_double b N X) (logValue_double b N (b.rnd (1 + b.acoshRoot X)))).1
  unfold Machine.acoshPlain
  set p := b.logValue N X
  set q := b.logValue N (b.rnd (1 + b.acoshRoot X))
  have l₁ := neg_abs_le p; have l₂ := neg_abs_le q
  have : -(11 * η) ≤ p + q := by linarith
  have hv : -(12 * η) ≤ b.rnd (p + q) := by
    have := (abs_le.1 r).1
    rcases abs_cases (p + q) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e, hU] at this <;> linarith
  rcases abs_cases (b.rnd (p + q)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

/-- Where `1 − 1/x²`, or the slope's `x² − 1`, gives no number: the code's bound is infinite there, or none. -/
def acoshPole (sharp : Bool) (rd : Reading) (X : ℝ) : Prop := ¬(1 < X ∨ (X = 1 ∧ sharp = true ∧ rd = .exact))

noncomputable def acoshFpValue (b : Build) (size : AHypSize) (x : ℚ) (rd : Reading) : ℝ := b.acoshValue size.sharp size.N (rd.double b x)
noncomputable def acoshAttemptBound (b : Build) (size : AHypSize) (x : ℚ) (rd : Reading) : ℝ :=
  let X := rd.double b x
  b.fpInputBound rd (b.acoshFpBound size.sharp size.AcoshRel size.AhRel size.AcoshAbs size.AcoshRoot X (acoshFpValue b size x rd)) X
    (b.acoshSlope X)

set_option maxHeartbeats 1000000 in
/-- **acosh on the double tier.** -/
theorem acosh_result (b : Build) (size : AHypSize) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) (x₀ : 1 ≤ (x : ℝ))
    (x₁ : (x : ℝ) ≤ 2 ^ 64) (np : ¬acoshPole size.sharp rd (rd.double b x)) :
    KernelResult (acoshFpValue b size x rd) (acoshAttemptBound b size x rd) (arcosh x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have hη' := Build.η_le_U
  have ηs := small_facts
  have tη : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have ts := two_five_hundred
  obtain ⟨Xd, -, -, -⟩ := reading_near b hrd
  have near := reading_near4 b hrd
  obtain ⟨R₀, R₁⟩ := hlRel_bounds
  have hR := size.hAcoshRel
  unfold acoshAttemptBound acoshFpValue
  dsimp only
  unfold acoshPole at np
  rw [not_not] at np
  set X := rd.double b x with hX
  rcases np with X₁ | ⟨X₁, hs, he⟩
  swap
  · -- at 1 the sharp form is exact
    have xe : (x : ℝ) = 1 := by rw [← X₁, hX, he]; rfl
    have v : b.acoshSharp 1 = 0 := by
      have z : b.root (b.rnd (0 * 0 + b.rnd (0 + 0))) = 0 := by simp [b.rnd_eq isDouble_zero, b.root_eq]
      have t : b.twoSum 0 0 = ⟨0, 0⟩ := by simp [Machine.twoSum, b.rnd_eq isDouble_zero]
      unfold Machine.acoshSharp; dsimp only; rw [sub_self, b.rnd_eq isDouble_zero, z, t]; exact log1p_zero b
    rw [hs, he, X₁, xe]
    simp only [Machine.acoshValue, Machine.acoshFpBound, ite_true]
    rw [v, arcosh_zero]
    obtain ⟨B₁, -⟩ := expBound_ge b (by linarith : 0 ≤ size.AcoshRel) le_rfl
    refine ⟨isDouble_zero, B₁, ?_, ?_⟩
    · change U * |(0 : ℝ)| ≤ b.expBound size.AcoshRel 0; simp; linarith
    · change |(0 : ℝ) - 0| ≤ 1.2 * b.expBound size.AcoshRel 0; simp; linarith
  have Xa : |X| = X := abs_of_pos (by linarith)
  have Xp := Xd.past_one X₁
  rw [Xa] at near
  have Xb : X ≤ 2 ^ 100 := by
    have := (abs_le.1 near).2
    have : 4.01 * U * X ≤ 1e-9 * X := by gcongr; rw [hU]; norm_num
    norm_num at x₁ ⊢; linarith
  have rX : 0 < X ^ 2 - 1 := by nlinarith
  have S₀ : 0 < √(X ^ 2 - 1) := sqrt_pos.2 rX
  have SS := mul_self_sqrt rX.le
  -- the result is far above the least doubles
  have A₁ : U ≤ arcosh X := by
    have h₁ : log X ≤ arcosh X := by unfold arcosh; exact log_le_log (by linarith) (by linarith)
    have h₂ := one_sub_inv_le_log_of_pos (by linarith : 0 < X)
    have h₃ : U ≤ 1 - X⁻¹ := by
      have : X⁻¹ ≤ (1 + 2 * U)⁻¹ := by gcongr
      have : (1 + 2 * U)⁻¹ ≤ 1 - U := by rw [inv_le_iff_one_le_mul₀ (by linarith), hU]; norm_num
      linarith
    linarith
  have A₀ : 0 ≤ arcosh X := by linarith
  set v := b.acoshValue size.sharp size.N X with hv
  -- the kernel
  have K : IsDouble v ∧ IsDouble (b.acoshFpBound size.sharp size.AcoshRel size.AhRel size.AcoshAbs size.AcoshRoot X v)
      ∧ 2 ^ (-500 : ℤ) ≤ b.acoshFpBound size.sharp size.AcoshRel size.AhRel size.AcoshAbs size.AcoshRoot X v
      ∧ U * |v| ≤ b.acoshFpBound size.sharp size.AcoshRel size.AhRel size.AcoshAbs size.AcoshRoot X v
      ∧ |v - arcosh X| ≤ 1.187 * b.acoshFpBound size.sharp size.AcoshRel size.AhRel size.AcoshAbs size.AcoshRoot X v := by
    rw [hv]
    cases hs : size.sharp with
    | true =>
      simp only [Machine.acoshValue, Machine.acoshFpBound, ite_true]
      have e := acoshSharp_err b Xd X₁.le Xb
      have vd : IsDouble (b.acoshSharp X) := log1p_double b _ _
      have small : (2.11 * ((hlRel : ℚ) : ℝ) + 6.6 * U) * arcosh X ≤ 1e-9 * arcosh X := by
        gcongr; rw [U_val] at *; linarith
      have ηU : η ≤ 1e-6 * U := by rw [hU] at hη' ⊢; norm_num at hη' ⊢; linarith
      have m₀ : 0 ≤ b.acoshSharp X := by have := (abs_le.1 e).1; linarith
      set m := b.acoshSharp X
      have Rp : 5 * U ≤ size.AcoshRel := by linarith
      obtain ⟨B₁, B₂⟩ := expBound_ge b (by linarith : 0 ≤ size.AcoshRel) m₀
      have Um : 5 * (U * m) ≤ size.AcoshRel * m := by rw [← mul_assoc]; gcongr
      have Um₀ : 0 ≤ U * m := by positivity
      refine ⟨vd, b.rnd_double _, B₁, by rw [abs_of_nonneg m₀]; linarith, ?_⟩
      have Am : arcosh X ≤ 1.00001 * m + 101 * η := by have := (abs_le.1 e).1; linarith
      set R := ((hlRel : ℚ) : ℝ)
      have s₁ : (2.11 * R + 6.6 * U) * arcosh X ≤ (2.11 * R + 6.6 * U) * (1.00001 * m + 101 * η) := by gcongr
      have s₂ : (2.11 * R + 6.6 * U) * η ≤ 1 * η := by gcongr; rw [U_val] at *; linarith
      have s₃ : (2 * R + 6.02 * U) * m ≤ 1.0001 * size.AcoshRel * m := by gcongr
      have Rm : 0 ≤ R * m := by positivity
      generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
      linarith
    | false =>
      simp only [Machine.acoshValue, Machine.acoshFpBound, Bool.false_eq_true, ite_false]
      obtain ⟨s₁, s₂, e⟩ := acoshPlain_err b size.h₁ size.h₂ Xd X₁ Xb
      obtain ⟨L₀, L₁⟩ := logRel_bounds size.h₁ size.h₂
      have L₂ := logRel_ge size.h₁ size.h₂
      have hR := size.hAh; have hA := size.hAcoshAbs; have hC := size.hAcoshRoot; have hT := size.hTop.1
      have vd : IsDouble (b.acoshPlain size.N X) := b.rnd_double _
      set m := b.acoshPlain size.N X
      set s := b.acoshRoot X
      set L := ((logRel size.N : ℚ) : ℝ)
      have m₀ := abs_nonneg m
      have sp : 0 < s := by linarith
      have small : (1.1701 * L + U) * |m| ≤ 0.001 * |m| := by gcongr; rw [hU]; linarith
      -- next to 1 the root's part is far below the value itself
      have part : 2.02 * U / s ≤ 2.4e-8 := by rw [div_le_iff₀ sp, hU]; linarith
      have pos : |m| ≤ m + 20 * U := (acoshPlain_nonneg b size.h₁ size.h₂ Xd X₁.le).trans (by rw [hU] at hη' ⊢; norm_num at hη' ⊢; linarith)
      have Cs : 2 * U / s ≤ size.AcoshRoot / s := by gcongr
      obtain ⟨B₁, B₂⟩ := acoshBound_ge b (by linarith : 0 ≤ size.AhRel) hT (by linarith : U ≤ size.AcoshAbs) (by linarith : 0 ≤ size.AcoshRoot) sp pos
      have r₁ : (L + U) * |m| ≤ 1.001 * size.AhRel * |m| := by gcongr
      have r₂ : 5 * U * |m| ≤ L * |m| := by gcongr
      have r₃ : size.AhRel * |m| ≤ 1 / 100 * |m| := by gcongr
      have Um₀ : 0 ≤ U * |m| := by positivity
      have c₁ : 2.02 * U / s = 1.01 * (2 * U / s) := by ring
      have c₀ : 0 ≤ 2 * U / s := by positivity
      refine ⟨vd, b.rnd_double _, B₁, ?_, e.trans ?_⟩
      all_goals
        rw [c₁] at *
        generalize 2 * U / s = c at *
        generalize size.AcoshRoot / s = c' at *
        rcases le_total 0 m with h | h
        · rw [abs_of_nonneg h] at *; rw [U_val] at *; linarith
        · rw [abs_of_nonpos h] at *; rw [U_val] at *; linarith
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := K
  have sl := acoshSlope_near b Xd X₁ Xb
  obtain ⟨l₁, l₂⟩ := sl.bounds (by norm_num)
  have l₀ := sl.pos' (by norm_num)
  have S₁ : 2.1e-8 ≤ √(X ^ 2 - 1) := le_sqrt_of_sq_le (by
    have : 4 * U ≤ X ^ 2 - 1 := by nlinarith
    refine le_trans ?_ this; rw [hU]; norm_num)
  set B := b.acoshFpBound size.sharp size.AcoshRel size.AhRel size.AcoshAbs size.AcoshRoot X v
  have B₀ : 0 < B := lt_of_lt_of_le t₀ k₃
  refine fp_result b (f := arcosh) hrd k₁ k₂ k₃ k₄ l₀.le ?_ k₅ (fun _ => ?_)
  · have h₁ : 1 / √(X ^ 2 - 1) ≤ 5e7 := by rw [div_le_iff₀ S₀]; linarith
    have h₂ : η * b.acoshSlope X ≤ η * 6e7 := by gcongr; linarith
    have h₃ : 1e12 * η ≤ 2 ^ (-500 : ℤ) := by
      have : η ≤ 2 ^ (-575 : ℤ) * 2 ^ (-500 : ℤ) := by
        unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have c : (2 : ℝ) ^ (-575 : ℤ) ≤ 1e-12 := (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-575 : ℤ) ≤ 2 ^ (-40 : ℤ)).trans (by norm_num)
      have : (2 : ℝ) ^ (-575 : ℤ) * 2 ^ (-500 : ℤ) ≤ 1e-12 * 2 ^ (-500 : ℤ) := by gcongr
      linarith
    linarith
  · -- the reading is within half of what the bound counts
    have D₁ : 2100 * (4.01 * U * X) ≤ √(X ^ 2 - 1) := by
      refine le_sqrt_of_sq_le ?_
      have h₁ : (2100 * (4.01 * U * X)) ^ 2 = (2100 * 4.01) ^ 2 * U * U * X ^ 2 := by ring
      have h₂ : (2100 * 4.01 : ℝ) ^ 2 * U * U * X ^ 2 ≤ 1e-8 * U * X ^ 2 := by gcongr; rw [hU]; norm_num
      rw [h₁]; nlinarith
    obtain ⟨m, -⟩ := arcosh_move X₁ x₀ near D₁
    refine m.trans ?_
    rw [Xa]
    have e₁ : 2.01 * (4.01 * U * X) / √(X ^ 2 - 1) = 8.0601 * (U * X * (1 / √(X ^ 2 - 1))) := by ring
    have e₂ : 1 / 2 ^ 50 * X * b.acoshSlope X = 8 * (U * X * b.acoshSlope X) := by rw [hU]; ring
    have h : U * X * (0.9999999 * (1 / √(X ^ 2 - 1))) ≤ U * X * b.acoshSlope X := by gcongr
    have h₀ : 0 ≤ U * X * b.acoshSlope X := by positivity
    rw [e₁, e₂]; linarith

/-! ## atanh -/

theorem atanhSlope_near (b : Build) {X : ℝ} (hX : IsDouble X) (h : |X| < 1) : Rel (b.atanhSlope X) (1 / ((1 - X) * (1 + X))) 5 := by
  have U₀ := U_pos
  have Xa := hX.abs.below_one h
  obtain ⟨a₁, a₂⟩ := abs_le.1 Xa
  have lu : (1 : ℝ) / 2 ^ 250 ≤ U * U := by rw [U_val]; norm_num
  have uu : U * U ≤ U * 1 := by gcongr; rw [U_val]; norm_num
  have p := (Rel.refl (by linarith : 0 < 1 - X)).rnd b (by norm_num) (low_900 (by linarith))
  have q := (Rel.refl (by linarith : 0 < 1 + X)).rnd b (by norm_num) (low_900 (by linarith))
  have big : U * U ≤ (1 - X) * (1 + X) := by gcongr <;> linarith
  have r := (p.mul q (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 (lu.trans big))
  have top : (1 - X) * (1 + X) ≤ 1 := by nlinarith [sq_nonneg X]
  exact (((Rel.refl one_pos).div r (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 (low_one (by
    rw [le_div_iff₀ r.pos]; linarith)))).mono (by norm_num)

/-- A reading that reaches ±1: the code's quotient is infinite there, or so large that its bound decides nothing. -/
def atanhPole (X : ℝ) : Prop := 1 ≤ |X|

noncomputable def atanhFpValue (b : Build) (size : AHypSize) (x : ℚ) (rd : Reading) : ℝ :=
  Machine.signed (rd.double b x) (b.atanhValue size.N |rd.double b x|)
noncomputable def atanhAttemptBound (b : Build) (size : AHypSize) (x : ℚ) (rd : Reading) : ℝ :=
  let X := rd.double b x
  b.fpInputBound rd (b.logAbsBound size.Rel size.AtanhAbs (b.atanhValue size.N |X|)) X (b.atanhSlope X)

set_option maxHeartbeats 1000000 in
/-- **atanh on the double tier keeps its bound where it decides.** An input that is no double exactly needs a notch of at
most 1 (`near_pole_ok`). -/
theorem atanh_result (b : Build) (size : AHypSize) {o : Out} (ho : o.Small) {x : ℚ} {rd : Reading} (hrd : rd.Fits x)
    (x₀ : |(x : ℝ)| < 1) (fine : rd = .exact ∨ o.p ≤ o.q) (np : ¬atanhPole (rd.double b x)) {j : ℤ}
    (hj : b.fpDecide o (atanhFpValue b size x rd) (atanhAttemptBound b size x rd) = some j) :
    KernelResult (atanhFpValue b size x rd) (atanhAttemptBound b size x rd) (artanh x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have hη' := Build.η_le_U
  obtain ⟨Xd, -, -, -⟩ := reading_near b hrd
  have near := reading_near4 b hrd
  unfold atanhPole at np
  push Not at np
  unfold atanhAttemptBound atanhFpValue at hj ⊢
  dsimp only at hj ⊢
  set X := rd.double b x with hX
  have X₀ := abs_nonneg X
  have far := Xd.abs.below_one np
  -- the kernel
  have e := atanhValue_err b size.h₁ size.h₂ Xd.abs X₀ np
  obtain ⟨L₀, L₁⟩ := logRel_bounds size.h₁ size.h₂
  have L₂ := logRel_ge size.h₁ size.h₂
  have hR := size.hRel; have hA := size.hAtanhAbs; have hT := size.hTop.2
  have md : IsDouble (b.atanhValue size.N |X|) := b.rnd_double _
  have A₀ : 0 ≤ artanh |X| := artanh_nonneg X₀
  obtain ⟨se, sa⟩ := signed_err artanh_neg' X (b.atanhValue size.N |X|)
  set m := b.atanhValue size.N |X|
  set L := ((logRel size.N : ℚ) : ℝ)
  have m₀ := abs_nonneg m
  have small : 1.1701 * L * |m| ≤ 0.001 * |m| := by gcongr; linarith
  have pos : |m| ≤ m + 20 * U := by
    have := (abs_le.1 e).1
    rcases le_total 0 m with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h] at *; rw [U_val] at *; linarith
  obtain ⟨B₁, B₂⟩ := logAbsBound_ge b (by linarith : 0 ≤ size.Rel) hT (by linarith : U ≤ size.AtanhAbs) pos
  have Bd : IsDouble (b.logAbsBound size.Rel size.AtanhAbs m) := b.rnd_double _
  have s₁ : L * |m| ≤ 1.001 * size.Rel * |m| := by gcongr
  have s₂ : 5 * U * |m| ≤ L * |m| := by gcongr
  have s₃ : size.Rel * |m| ≤ 1 / 100 * |m| := by gcongr
  have Um₀ : 0 ≤ U * |m| := by positivity
  have K : U * |m| ≤ b.logAbsBound size.Rel size.AtanhAbs m ∧ |m - artanh (|X|)| ≤ 1.187 * b.logAbsBound size.Rel size.AtanhAbs m := by
    refine ⟨?_, e.trans ?_⟩
    all_goals
      rcases le_total 0 m with h | h
      · rw [abs_of_nonneg h] at *; rw [U_val] at *; linarith
      · rw [abs_of_nonpos h] at *; rw [U_val] at *; linarith
  set B := b.logAbsBound size.Rel size.AtanhAbs m
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have B₀ : 0 < B := lt_of_lt_of_le t₀ B₁
  -- the slope
  have sl := atanhSlope_near b Xd np
  obtain ⟨l₁, l₂⟩ := sl.bounds (by norm_num)
  have l₀ := sl.pos' (by norm_num)
  have prod : (1 - X) * (1 + X) = (1 - |X|) * (1 + |X|) := by have := abs_mul_abs_self X; linarith
  rw [prod] at l₁ l₂
  have p₀ : 0 < 1 - |X| := by linarith
  have q₀ : 0 < 1 + |X| := by linarith
  set sp := b.atanhSlope X
  have ηs : 3 * η * (1 + sp) ≤ 0.001 * B := by
    have h₁ : 1 / ((1 - |X|) * (1 + |X|)) ≤ 1 / U := by gcongr; nlinarith
    have h₂ : sp ≤ 2 ^ 54 := by
      have : (1 : ℝ) / U = 2 ^ 53 := by rw [hU]; norm_num
      rw [this] at h₁
      generalize 1 / ((1 - |X|) * (1 + |X|)) = w at *
      norm_num at h₁ ⊢; linarith
    have h₃ : 3 * η * (1 + sp) ≤ 3 * η * (1 + 2 ^ 54) := by gcongr
    have h₄ : 1e30 * η ≤ 2 ^ (-500 : ℤ) := by
      have : η ≤ 2 ^ (-575 : ℤ) * 2 ^ (-500 : ℤ) := by
        unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have c : (2 : ℝ) ^ (-575 : ℤ) ≤ 1e-30 := (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-575 : ℤ) ≤ 2 ^ (-100 : ℤ)).trans (by norm_num)
      have : (2 : ℝ) ^ (-575 : ℤ) * 2 ^ (-500 : ℤ) ≤ 1e-30 * 2 ^ (-500 : ℤ) := by gcongr
      linarith
    norm_num at h₃; linarith
  refine fp_result b (f := artanh) hrd (signed_double md) Bd B₁ (by rw [sa]; exact K.1) l₀.le (by linarith) (by rw [se]; exact K.2) (fun _ => ?_)
  -- the input's part, where the result decides
  change |artanh X - artanh x| ≤ 1.1 * (1 / 2 ^ 50 * |X| * sp) + 0.005 * B
  by_cases ex : rd = .exact
  · have : X = x := by rw [hX, ex]; rfl
    rw [this, sub_self, abs_zero]; positivity
  have up := fpInputBound_ge b rd (x := X) Bd l₀.le
  have part := fpInputBound_input b ex (B := B) (x := X) l₀.le ηs
  have d := fpDecide_bound' b ho (signed_double md) (B₁.trans up) (by rw [sa]; exact K.1.trans up) hj
  have f₁ : 1 ≤ o.factor := by
    have h : (o.p : ℝ) ≤ o.q := by exact_mod_cast fine.resolve_left ex
    have p₁ : (0 : ℝ) < o.p := by exact_mod_cast o.hp
    unfold Out.factor; rw [le_div_iff₀ p₁]; linarith
  set B' := b.fpInputBound rd B X sp
  have B'₁ : B' ≤ 0.4 := by
    have : B' * 1 ≤ B' * o.factor := by have := B₀.le.trans up; gcongr
    linarith
  -- a decided bound puts the reading's error below half of the distance to the pole
  set D := 4.01 * U * |X| with hD
  have D₀ : 0 ≤ D := by positivity
  have slope_ge : 0.9999999 * (D / ((1 - |X|) * (1 + |X|))) ≤ D * sp := by
    have : D * (0.9999999 * (1 / ((1 - |X|) * (1 + |X|)))) ≤ D * sp := by gcongr
    have e : D * (0.9999999 * (1 / ((1 - |X|) * (1 + |X|)))) = 0.9999999 * (D / ((1 - |X|) * (1 + |X|))) := by ring
    linarith
  have scale : 1 / 2 ^ 50 * |X| * sp = 8 / 4.01 * (D * sp) := by rw [hD, hU]; ring
  rw [scale] at part ⊢
  have T₀ : 0 ≤ D / ((1 - |X|) * (1 + |X|)) := by positivity
  have close : D ≤ 0.41 * (1 - |X|) := by
    have h : D / ((1 - |X|) * (1 + |X|)) ≤ 0.2026 := by norm_num at part slope_ge ⊢; linarith
    rw [div_le_iff₀ (by positivity)] at h
    nlinarith
  have mv := artanh_move np x₀ near (by
    rw [hD]; calc 4.01 * U * |X| ≤ 4.01 * U * 1 := by gcongr
      _ ≤ _ := by rw [hU]; norm_num) close (by norm_num)
  refine mv.trans ?_
  -- both sides over the slope's denominator
  have h₁ : 1 / 2 * (D / (1 - |X|) / (1 - 0.41) + 1.0011 * D / (1 + |X|)) ≤ 1.75 * (D / ((1 - |X|) * (1 + |X|))) := by
    have e : 1 / 2 * (D / (1 - |X|) / (1 - 0.41) + 1.0011 * D / (1 + |X|))
        = D / ((1 - |X|) * (1 + |X|)) * (1 / 2 * ((1 + |X|) / (1 - 0.41) + 1.0011 * (1 - |X|))) := by field_simp
    rw [e, mul_comm (1.75 : ℝ)]
    gcongr
    have : (1 + |X|) / (1 - 0.41) ≤ 1.695 * (1 + |X|) := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  norm_num at h₁ slope_ge ⊢; linarith

end Libq
