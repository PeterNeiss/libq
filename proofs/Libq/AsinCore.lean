module

public import Libq.AtanCore
public import Libq.RootCore

/-!
# asin and acos of the integer path

`arcsin_core` (include/q/math/detail/cores.hpp) with `asin_q`: within its stated error at every precision up to 2¹²
bits. Up to 1/2, asin u = atan(u/√(1 − u²)) from `rsqrt_q` and `atan_fixed`; past it the half-angle form
asin |x| = π/2 − 2·asin √((1 − |x|)/2), from the floor of an exact root. The core's values depend on x alone, not on how
the code holds the fraction: a rounded quotient and the floor of a root of a fraction are both functions of its value.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `asin_q`: asin u at scale `2^S` for |u| ≤ 2^S/2, as `atan_fixed` of u·(1/√(1 − u²)), each product cut toward 0. -/
def asinQ (S : ℕ) (u : ℤ) : ℤ :=
  atanFixed S (truncDiv (u * rsqrtQ S (2 ^ S - truncDiv (u * u) (2 ^ S)).toNat) (2 ^ S))

/-- `arcsin_core::run<W>`: asin x, or acos x (`acos`), for |x| ≤ 1. -/
def arcsinCore (acos : Bool) (x : ℚ) (W : ℕ) : Approx :=
  let S := W + 12
  if |x| ≤ 1 / 2 then
    let a := asinQ S (toScale x S)
    if acos then ⟨piQ (S - 1) - a, S, 16⟩ else ⟨a, S, 15⟩
  else
    let y := (1 - |x|) / 2
    let a := asinQ S (iroot 2 (y.num.natAbs * y.den * 2 ^ (2 * S)) / y.den : ℕ)
    if acos then (if x < 0 then ⟨piQ S - 2 * a, S, 33⟩ else ⟨2 * a, S, 32⟩)
    else ⟨if x < 0 then -(piQ (S - 1) - 2 * a) else piQ (S - 1) - 2 * a, S, 33⟩

/-! ## asin_q -/

/-- **`asin_q`** for u within `du ≤ 1` units of X·2^S, |X| ≤ 1/2: within 10 units of asin X. The quotient that
`atan_fixed` takes is within 3 + 1.6·du (the comment's 6 and 7). -/
theorem asinQ_err {S : ℕ} (hS : 24 ≤ S) (hS' : S ≤ 8192) {u : ℤ} {X du : ℝ} (hX : |X| ≤ 1 / 2) (hdu : du ≤ 1)
    (hu : |(u : ℝ) - X * 2 ^ S| ≤ du) : |(asinQ S u : ℝ) - arcsin X * 2 ^ S| ≤ 10 := by
  have B₀ := scale_big hS
  have P₀ : (0 : ℝ) < 2 ^ S := by positivity
  have du₀ : 0 ≤ du := (abs_nonneg _).trans hu
  obtain ⟨X₁, X₂⟩ := abs_le.1 hX
  have XX : X ^ 2 ≤ 1 / 4 := by nlinarith
  -- the square
  have hv := truncDiv_err (u * u) (d := 2 ^ S) (by positivity)
  set v := truncDiv (u * u) (2 ^ S) with hvdef
  push_cast at hv
  set P : ℝ := 2 ^ S with hP
  set e₁ := (u : ℝ) - X * P with he₁
  have ue : (u : ℝ) = X * P + e₁ := by rw [he₁]; ring
  have sq : |(u : ℝ) * u / P - X ^ 2 * P| ≤ du + 1 / P := by
    have e : (u : ℝ) * u / P - X ^ 2 * P = e₁ * (2 * X * P + e₁) / P := by rw [ue]; field_simp; ring
    rw [e, abs_div, abs_of_pos P₀, div_le_iff₀ P₀, abs_mul]
    have h₁ : |2 * X * P + e₁| ≤ P + 1 := by
      have : |2 * X * P| ≤ P := by rw [abs_mul, abs_mul, abs_of_pos P₀]; norm_num; nlinarith
      calc _ ≤ |2 * X * P| + |e₁| := abs_add_le _ _
        _ ≤ _ := by linarith
    have h₂ : |e₁| * |2 * X * P + e₁| ≤ du * (P + 1) := mul_le_mul hu h₁ (abs_nonneg _) du₀
    have : (du + 1 / P) * P = du * P + 1 := by field_simp
    rw [this]; nlinarith
  -- 1 − u², and the root's argument M' = m/2^S
  set m : ℤ := 2 ^ S - v with hm
  have dm : |(m : ℝ) - (1 - X ^ 2) * P| ≤ 1 + du + 1 / P := by
    have e : (m : ℝ) - (1 - X ^ 2) * P = -(((v : ℝ) - u * u / P) + (u * u / P - X ^ 2 * P)) := by
      rw [hm]; push_cast; ring
    rw [e, abs_neg]
    calc _ ≤ |(v : ℝ) - u * u / P| + |(u : ℝ) * u / P - X ^ 2 * P| := abs_add_le _ _
      _ ≤ _ := by linarith
  set M' := (m : ℝ) / P with hM'
  have mM : (m : ℝ) = M' * P := by rw [hM']; field_simp
  have iP : 1 / P ≤ 1 / 16777216 := by gcongr
  obtain ⟨dm₁, dm₂⟩ := abs_le.1 dm
  have M₀ : 0.7499 ≤ M' := by
    rw [hM', le_div_iff₀ P₀]
    have : 0.0001 * P ≥ 3 := by linarith
    have : 1 / P * P = 1 := by field_simp
    nlinarith
  have M₁ : M' ≤ 1.0001 := by
    rw [hM', div_le_iff₀ P₀]
    have : 1 / P * P = 1 := by field_simp
    nlinarith
  have m₀ : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := by rw [mM]; positivity
    exact_mod_cast this
  have mN : ((m.toNat : ℕ) : ℝ) = M' * 2 ^ S := by
    have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg m₀
    rw [show ((m.toNat : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast this]; exact mM
  -- 1/√M'
  have hr := rsqrtQ_err hS mN (by linarith) (by linarith)
  set r := rsqrtQ S m.toNat
  set s' := √M' with hs'
  set s := √(1 - X ^ 2) with hs
  have s'₀ : 0.8659 ≤ s' := le_sqrt_of_sq_le (by linarith)
  have s₀ : 0.866 ≤ s := le_sqrt_of_sq_le (by linarith)
  have ss' : s' ^ 2 = M' := sq_sqrt (by linarith)
  have ss : s ^ 2 = 1 - X ^ 2 := sq_sqrt (by linarith)
  set ρ := (r : ℝ) * s' / P - 1 with hρ
  have hρ' : |ρ| ≤ 2.7 / P := hr
  have rP : (r : ℝ) / P = (1 + ρ) / s' := by rw [hρ]; field_simp; ring
  -- the quotient
  have ht := truncDiv_err (u * r) (d := 2 ^ S) (by positivity)
  set t := truncDiv (u * (r : ℤ)) (2 ^ S) with htdef
  push_cast at ht
  rw [← hP] at ht
  have split : (u : ℝ) * r / P - X / s * P
      = e₁ * (1 + ρ) / s' + X * (P * ρ) / s' + X * (P * (1 - X ^ 2) - m) / (s * s' * (s + s')) := by
    have e₂ : P * (1 - X ^ 2) - m = P * (s ^ 2 - s' ^ 2) := by rw [ss, ss', mM]; ring
    rw [e₂, show (u : ℝ) * r / P = u * (r / P) by ring, rP, ue]
    have : 0 < s := by linarith
    have : 0 < s' := by linarith
    field_simp; ring
  have i' : 1 / s' ≤ 1.1549 := by rw [div_le_iff₀ (by linarith)]; linarith
  have i₃ : 1 / (s * s' * (s + s')) ≤ 0.7701 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0.866 * 0.8659 ≤ s * s' := mul_le_mul s₀ s'₀ (by norm_num) (by linarith)
    have : 0.866 * 0.8659 * (0.866 + 0.8659) ≤ s * s' * (s + s') :=
      mul_le_mul this (by linarith) (by norm_num) (by positivity)
    linarith
  have a₁ : |e₁ * (1 + ρ) / s'| ≤ du * (1 + 2.7 / P) * 1.1549 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < s'), div_eq_mul_one_div, abs_mul]
    have : |1 + ρ| ≤ 1 + 2.7 / P := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have := mul_le_mul hu this (abs_nonneg _) du₀
    exact mul_le_mul this i' (by positivity) (by positivity)
  have a₂ : |X * (P * ρ) / s'| ≤ 1 / 2 * 2.7 * 1.1549 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < s'), div_eq_mul_one_div, abs_mul, abs_mul, abs_of_pos P₀]
    have : P * |ρ| ≤ 2.7 := by rw [← le_div_iff₀' P₀]; exact hρ'
    have := mul_le_mul hX this (by positivity) (by norm_num)
    exact mul_le_mul this i' (by positivity) (by positivity)
  have a₃ : |X * (P * (1 - X ^ 2) - m) / (s * s' * (s + s'))| ≤ 1 / 2 * (1 + du + 1 / P) * 0.7701 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < s * s' * (s + s')), div_eq_mul_one_div, abs_mul]
    have : |P * (1 - X ^ 2) - m| ≤ 1 + du + 1 / P := by
      rw [abs_sub_comm, show P * (1 - X ^ 2) = (1 - X ^ 2) * P by ring]; exact dm
    have := mul_le_mul hX this (abs_nonneg _) (by norm_num)
    exact mul_le_mul this i₃ (by positivity) (by positivity)
  have tq : |(t : ℝ) - X / s * P| ≤ 3 + 1.6 * du := by
    have : |(t : ℝ) - X / s * P| ≤ |(t : ℝ) - u * r / P| + (|e₁ * (1 + ρ) / s'| + |X * (P * ρ) / s'|
        + |X * (P * (1 - X ^ 2) - m) / (s * s' * (s + s'))|) := by
      calc _ = |((t : ℝ) - u * r / P) + ((u : ℝ) * r / P - X / s * P)| := by congr 1; ring
        _ ≤ |(t : ℝ) - u * r / P| + |(u : ℝ) * r / P - X / s * P| := abs_add_le _ _
        _ ≤ _ := by
          rw [split]; gcongr
          exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    have : du * (2.7 / P) ≤ 2.7 / 16777216 := by
      calc du * (2.7 / P) ≤ 1 * (2.7 / P) := by gcongr
        _ ≤ _ := by rw [one_mul, div_eq_mul_one_div, div_eq_mul_one_div 2.7]; gcongr
    linarith
  -- atan of the quotient
  have τ₁ : |X / s| ≤ 1 := by
    have : (0 : ℝ) < s := by linarith
    rw [abs_div, abs_of_pos this, div_le_one this]; linarith
  have a := atanFixed_err hS hS' τ₁ (by linarith) tq
  rw [← arcsin_eq_arctan ⟨by linarith, by linarith⟩] at a
  unfold asinQ
  rw [← hvdef, ← hm, ← htdef]
  linarith

/-! ## The half-angle form -/

theorem arcsin_half_angle {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) : arcsin a = π / 2 - 2 * arcsin √((1 - a) / 2) := by
  set y := (1 - a) / 2 with hy
  have y₀ : 0 ≤ y := by rw [hy]; linarith
  have y₁ : y ≤ 1 / 2 := by rw [hy]; linarith
  have s₁ : √y ≤ 1 := sqrt_le_one.2 (by linarith)
  set θ := arcsin √y
  have θ₀ : 0 ≤ θ := arcsin_nonneg.2 (sqrt_nonneg _)
  have θ₁ := arcsin_le_pi_div_two √y
  have sθ : sin θ = √y := sin_arcsin (by linarith [sqrt_nonneg y]) s₁
  have e : sin (π / 2 - 2 * θ) = a := by
    rw [sin_pi_div_two_sub, cos_two_mul, cos_sq', sθ, sq_sqrt y₀, hy]; ring
  rw [← e, arcsin_sin (by linarith) (by linarith)]

/-! ## The core -/

theorem coreSpec_12 {W : ℕ} {v : ℤ} {e : ℕ} {y : ℝ} (h : |(v : ℝ) - y * 2 ^ (W + 12)| ≤ e) (he : e ≤ 33) :
    CoreSpec ⟨v, (W + 12 : ℕ), e⟩ y W := by
  refine ⟨?_, by dsimp only; omega, ?_⟩
  · unfold Approx.Holds; dsimp only; rw [zpow_natCast, abs_sub_comm]; exact h
  · dsimp only
    have : (e : ℝ) ≤ 33 := by exact_mod_cast he
    rw [zpow_neg, zpow_natCast, pow_add]
    have P : (0 : ℝ) < 2 ^ W := by positivity
    rw [show (1 : ℝ) / 2 ^ (W + 4) = 1 / (2 ^ W * 16) by rw [pow_add]; norm_num]
    rw [show 2 * (e : ℝ) * (2 ^ W * 2 ^ 12)⁻¹ = 2 * e / (2 ^ W * 4096) by norm_num; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **`arcsin_core`** is within its error at every precision up to 2^4096, for any |x| ≤ 1. -/
theorem arcsinCore_spec {W : ℕ} (hW : 16 ≤ W) (hW' : W ≤ 4096) {x : ℚ} (hx : |(x : ℝ)| ≤ 1) (acos : Bool) :
    CoreSpec (arcsinCore acos x W) (if acos then arccos x else arcsin x) W := by
  have hS : 24 ≤ W + 12 := by omega
  have hS' : W + 12 ≤ 8192 := by omega
  have hp : |(piQ (W + 11) : ℝ) - π / 2 * 2 ^ (W + 12)| ≤ 1 := by
    have := piQ_err (W + 11)
    rwa [show π / 2 * (2 : ℝ) ^ (W + 12) = π * 2 ^ (W + 11) by rw [pow_succ]; ring]
  have pq := piQ_err (W + 12)
  obtain ⟨x₁, x₂⟩ := abs_le.1 hx
  unfold arcsinCore
  dsimp only
  rw [show W + 12 - 1 = W + 11 by omega]
  by_cases h : |x| ≤ 1 / 2
  · rw [ite_eq_left h]
    have h' : |(x : ℝ)| ≤ 1 / 2 := by
      have h2 : ((|x| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.2 h
      rwa [Rat.cast_abs, show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num] at h2
    have a := asinQ_err hS hS' h' (by norm_num : (1 / 2 : ℝ) ≤ 1) (u := toScale x (W + 12 : ℕ)) (by
      have := toScale_err x (W + 12 : ℕ); rwa [zpow_natCast] at this)
    set A := asinQ (W + 12) (toScale x (W + 12 : ℕ))
    cases acos with
    | true =>
      refine coreSpec_12 ?_ (by norm_num)
      simp only [ite_true]
      rw [arccos_eq_pi_div_two_sub_arcsin, Int.cast_sub]
      calc _ = |((piQ (W + 11) : ℝ) - π / 2 * 2 ^ (W + 12)) - ((A : ℝ) - arcsin x * 2 ^ (W + 12))| := by
            congr 1; ring
        _ ≤ _ := abs_sub _ _
        _ ≤ ((16 : ℕ) : ℝ) := by norm_num; linarith
    | false =>
      refine coreSpec_12 ?_ (by norm_num)
      simp only [Bool.false_eq_true, ite_false]
      exact a.trans (by norm_num)
  · rw [ite_eq_right h]
    have h' : 1 / 2 < |(x : ℝ)| := by
      have h2 : ((1 / 2 : ℚ) : ℝ) < ((|x| : ℚ) : ℝ) := Rat.cast_lt.2 (not_le.1 h)
      rwa [Rat.cast_abs, show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num] at h2
    set y : ℚ := (1 - |x|) / 2 with hy
    have yR : (y : ℝ) = (1 - |(x : ℝ)|) / 2 := by rw [hy]; push_cast; rfl
    have y₀ : (0 : ℝ) ≤ y := by rw [yR]; linarith [abs_le.2 ⟨x₁, x₂⟩]
    have y₁ : (y : ℝ) ≤ 1 / 4 := by rw [yR]; linarith
    have key : (√(y : ℝ) * 2 ^ (W + 12) * y.den) ^ 2 = ((y.num.natAbs * y.den * 2 ^ (2 * (W + 12)) : ℕ) : ℝ) := by
      push_cast
      rw [num_den, abs_of_nonneg y₀, mul_pow, mul_pow, sq_sqrt y₀, ← pow_mul, mul_comm (W + 12) 2]; ring
    obtain ⟨q₁, q₂⟩ := floor_root (by norm_num) (iroot_spec (.inl rfl) _) y.den_pos (by positivity) key
    set q := iroot 2 (y.num.natAbs * y.den * 2 ^ (2 * (W + 12))) / y.den
    have s₁ : √(y : ℝ) ≤ 1 / 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have a := asinQ_err hS hS' (abs_le.2 ⟨by linarith [sqrt_nonneg (y : ℝ)], s₁⟩) le_rfl (u := (q : ℤ))
      (by rw [Int.cast_natCast, abs_le]; constructor <;> linarith)
    have ha := arcsin_half_angle (abs_nonneg (x : ℝ)) (abs_le.2 ⟨x₁, x₂⟩)
    rw [← yR] at ha
    set A := asinQ (W + 12) (q : ℤ)
    have two : |2 * ((A : ℝ) - arcsin √(y : ℝ) * 2 ^ (W + 12))| ≤ 20 := by rw [abs_mul, abs_two]; linarith
    cases acos with
    | true =>
      simp only [ite_true]
      by_cases n : x < 0
      · rw [ite_eq_left n]
        refine coreSpec_12 ?_ (by norm_num)
        have n' : (x : ℝ) < 0 := by exact_mod_cast n
        rw [show (x : ℝ) = -|(x : ℝ)| by rw [abs_of_neg n']; ring, arccos_neg, arccos_eq_pi_div_two_sub_arcsin, ha,
          Int.cast_sub, Int.cast_mul, Int.cast_two]
        calc _ = |((piQ (W + 12) : ℝ) - π * 2 ^ (W + 12)) - 2 * ((A : ℝ) - arcsin √(y : ℝ) * 2 ^ (W + 12))| := by
              congr 1; ring
          _ ≤ _ := abs_sub _ _
          _ ≤ ((33 : ℕ) : ℝ) := by norm_num; linarith
      · rw [ite_eq_right n]
        refine coreSpec_12 ?_ (by norm_num)
        have n' : (0 : ℝ) ≤ x := by exact_mod_cast not_lt.1 n
        rw [show (x : ℝ) = |(x : ℝ)| from (abs_of_nonneg n').symm, arccos_eq_pi_div_two_sub_arcsin, ha,
          Int.cast_mul, Int.cast_two]
        calc _ = |2 * ((A : ℝ) - arcsin √(y : ℝ) * 2 ^ (W + 12))| := by congr 1; ring
          _ ≤ ((32 : ℕ) : ℝ) := by norm_num; linarith
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine coreSpec_12 ?_ (by norm_num)
      have e : |(((piQ (W + 11) - 2 * A : ℤ)) : ℝ) - arcsin |(x : ℝ)| * 2 ^ (W + 12)| ≤ 21 := by
        rw [ha, Int.cast_sub, Int.cast_mul, Int.cast_two]
        calc _ = |((piQ (W + 11) : ℝ) - π / 2 * 2 ^ (W + 12)) - 2 * ((A : ℝ) - arcsin √(y : ℝ) * 2 ^ (W + 12))| := by
              congr 1; ring
          _ ≤ _ := abs_sub _ _
          _ ≤ _ := by linarith
      by_cases n : x < 0
      · rw [ite_eq_left n]
        have n' : (x : ℝ) < 0 := by exact_mod_cast n
        rw [abs_of_neg n', arcsin_neg] at e
        rw [Int.cast_neg]
        calc _ = |(((piQ (W + 11) - 2 * A : ℤ)) : ℝ) - -arcsin (x : ℝ) * 2 ^ (W + 12)| := by
              rw [← abs_neg]; congr 1; ring
          _ ≤ ((33 : ℕ) : ℝ) := e.trans (by norm_num)
      · rw [ite_eq_right n]
        have n' : (0 : ℝ) ≤ x := by exact_mod_cast not_lt.1 n
        rw [abs_of_nonneg n'] at e
        exact e.trans (by norm_num)

end Libq
