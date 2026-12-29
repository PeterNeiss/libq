module

public import Libq.GaExpCore

/-!
# sqrt of a multivector on the integer path

`ga_sqrt_core` (include/q/units/detail/geoalg_log.hpp) at any precision. For `x = s + y` with `y² = -z` a number,
`√x = w/2 + y/w`, where `w = √(2(s + m))` and `m = √(s² + z)`. Each part of the result is within the error that the core
states, even if that bound, a `double` in the code, comes out a tenth lower.
-/

@[expose] public section

namespace Libq
open Real

/-- **The formula is a square root**: with `y² = -z`, the square of `w/2 + y/w` is `s + y`. -/
theorem gaRoot_sq {s z : ℝ} (hq : 0 ≤ s ^ 2 + z) (h : 0 < s + √(s ^ 2 + z)) :
    let w := √(2 * (s + √(s ^ 2 + z)))
    (w / 2) ^ 2 + -z * (1 / w) ^ 2 = s ∧ 2 * (w / 2) * (1 / w) = 1 := by
  intro w
  have w₂ : w ^ 2 = 2 * (s + √(s ^ 2 + z)) := sq_sqrt (by linarith)
  have w₀ : w ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  have m₂ := sq_sqrt hq
  refine ⟨?_, by field_simp⟩
  rw [div_pow, div_pow, w₂, one_pow]
  field_simp
  nlinarith

/-! ## The code -/

/-- `t2 = 2(s + m)` at scale `2^T`, from `s` and `q = s² + z`, both exact. -/
def gaTwice (T : ℕ) (s q : ℚ) : ℤ := 2 * (nearDiv (s.num * 2 ^ T) s.den + sqrtQ q T)
/-- `w = √t2`, and its error in units. -/
def gaRootW (T : ℕ) (s q : ℚ) : ℕ := iroot 2 ((gaTwice T s q).toNat * 2 ^ T)
def gaRootWError (T w : ℕ) : ℚ := 4 / (1.8 * (w / 2 ^ T)) + 2

/-- A part and its bound: the scalar part `w/2`, at scale `2^(T+1)`, for `y` none, else `y/w` at scale `2^T`. -/
def gaRootPart (T : ℕ) (s q : ℚ) (y : Option ℚ) : ℤ × ℚ :=
  let w := gaRootW T s q
  let ew := gaRootWError T w
  match y with
  | none => (w, ew)
  | some y =>
    let g := truncDiv (2 ^ (2 * T)) w
    (nearDiv (g * y.num) y.den, (g / 2 ^ T * ew / (w / 2 ^ T - ew / 2 ^ T) + 2) * |y| + 2)

/-- `ga_sqrt_core::run<W>` where `t2 > 16`, with the bound `e` that the code's `double`s give. -/
def gaRootCore (G : ℕ) (s q : ℚ) (y : Option ℚ) (sign : ℤ) (e : ℚ) (W : ℕ) : Approx :=
  let T := W + 12 + G
  approxWithin (sign * (gaRootPart T s q y).1) (y.elim (T + 1) fun _ => T) e

/-- The principal value `√(-r) = √r i`: its blade part. -/
def gaRootPrincipal (G : ℕ) (r : ℚ) (sign : ℤ) (W : ℕ) : Approx := ⟨sign * sqrtQ r (W + 12 + G), W + 12 + G, 2⟩

/-! ## w -/

theorem gaTwice_err {T : ℕ} {s q : ℚ} (hq : 0 ≤ q) :
    (gaTwice T s q : ℝ) - 2 * (s + √q) * 2 ^ T ≤ 1 ∧ 2 * (s + √q) * 2 ^ T - gaTwice T s q ≤ 3 := by
  have a := abs_le.1 (readQ_err s T)
  have m := sqrtQ_err hq T
  unfold gaTwice
  push_cast
  constructor <;> linarith [a.1, a.2, m.1, m.2]

/-- `w` is within `1.53/w + 1` units of `√(2(s + m))`. -/
theorem gaRootW_err {T : ℕ} {s q : ℚ} (hq : 0 ≤ q) (h : 16 < gaTwice T s q) :
    let w := gaRootW T s q
    0 < w ∧ 0 < (s : ℝ) + √q ∧ |(w : ℝ) - √(2 * (s + √q)) * 2 ^ T| ≤ 1.53 * 2 ^ T / w + 1 := by
  intro w
  have t := gaTwice_err (T := T) (s := s) hq
  have t₁₇ : (17 : ℝ) ≤ gaTwice T s q := by exact_mod_cast h
  have r := iroot_spec (.inl rfl) ((gaTwice T s q).toNat * 2 ^ T)
  change IsRoot 2 _ w at r
  have tn : (((gaTwice T s q).toNat : ℕ) : ℝ) = gaTwice T s q := toNat_cast (by omega)
  generalize gaTwice T s q = t2 at *
  have p : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  have r₁ : (w : ℝ) ^ 2 ≤ t2 * 2 ^ T := by rw [← tn]; exact_mod_cast r.1
  have r₂ : (t2 : ℝ) * 2 ^ T < (w + 1) ^ 2 := by rw [← tn]; exact_mod_cast r.2
  have R₀ : 0 < (s : ℝ) + √q := by
    by_contra n
    have : 2 * ((s : ℝ) + √q) * 2 ^ T ≤ 0 := by nlinarith
    linarith [t.1]
  have w₄ : (4 : ℝ) ≤ w := by
    have : (3 : ℝ) < w := by
      by_contra n
      have : (0 : ℝ) ≤ w := Nat.cast_nonneg _
      nlinarith
    have : 3 < w := by exact_mod_cast this
    exact_mod_cast this
  generalize hw : (w : ℝ) = v at *
  refine ⟨by exact_mod_cast (hw ▸ by linarith : (0 : ℝ) < w), R₀, ?_⟩
  set X := √(2 * ((s : ℝ) + √q)) * 2 ^ T with hX
  have X₀ : 0 < X := by positivity
  have X₂ : X ^ 2 = 2 * (s + √q) * 2 ^ T * 2 ^ T := by rw [hX, mul_pow, sq_sqrt (by linarith)]; ring
  generalize 2 * ((s : ℝ) + √q) * 2 ^ T = R at *
  generalize (2 : ℝ) ^ T = P at *
  -- X is at least 0.97 of √t2, and so of v
  have X₁ : 0.97 * v ≤ X := by
    by_contra n
    push Not at n
    have : X ^ 2 < (0.97 * v) ^ 2 := by gcongr
    nlinarith
  have v₀ : 0 < v := by linarith
  rw [abs_le, ← sub_nonneg, ← sub_nonneg (a := 1.53 * P / v + 1)]
  constructor
  · -- X above v: X² ≤ (v + 1)² + 3P
    have : X ≤ v + 1 + 1.53 * P / v := by
      by_contra n
      push Not at n
      have k : 0 ≤ 1.53 * P / v := by positivity
      have e : 1.53 * P / v * v = 1.53 * P := by field_simp
      have : (v + 1 + 1.53 * P / v) ^ 2 < X ^ 2 := by gcongr
      nlinarith
    linarith
  · have : v - 1.53 * P / v ≤ X := by
      by_contra n
      push Not at n
      have k : 0 ≤ 1.53 * P / v := by positivity
      have e : 1.53 * P / v * v = 1.53 * P := by field_simp
      nlinarith
    linarith

/-! ## The parts -/

/-- **Each part is within nine tenths of its stated bound**: `w/2`, or `y/w`. -/
theorem gaRootPart_err {T : ℕ} {s q : ℚ} (hq : 0 ≤ q) (h : 16 < gaTwice T s q)
    (big : (gaRootW T s q : ℝ) ≤ 2 ^ (2 * T) / 100) (small : gaRootWError T (gaRootW T s q) < gaRootW T s q)
    (y : Option ℚ) :
    let v := gaRootPart T s q y
    |(v.1 : ℝ) - y.elim (√(2 * (s + √q)) / 2 * 2 ^ (T + 1)) fun y => y / √(2 * (s + √q)) * 2 ^ T| ≤ 0.9 * v.2 := by
  intro v
  obtain ⟨w₀, R₀, hw⟩ := gaRootW_err hq h
  have hv : v = gaRootPart T s q y := rfl
  unfold gaRootPart at hv
  dsimp only at hv hw
  have ewR : (gaRootWError T (gaRootW T s q) : ℝ) = 4 / 1.8 * 2 ^ T / gaRootW T s q + 2 := by
    have : (gaRootW T s q : ℝ) ≠ 0 := by exact_mod_cast w₀.ne'
    unfold gaRootWError; push_cast; field_simp
  have small : (gaRootWError T (gaRootW T s q) : ℝ) < gaRootW T s q := by exact_mod_cast small
  have w₀' : (0 : ℝ) < gaRootW T s q := by exact_mod_cast w₀
  have W₀ : 0 < √(2 * ((s : ℝ) + √q)) := sqrt_pos.2 (by linarith)
  have P₀ : (0 : ℝ) < 2 ^ T := by positivity
  -- the error is 0.69 of the bound
  have hw : |(gaRootW T s q : ℝ) - √(2 * (s + √q)) * 2 ^ T| ≤ 0.69 * gaRootWError T (gaRootW T s q) := by
    refine hw.trans ?_
    rw [ewR]
    have : 0 ≤ 2 ^ T / (gaRootW T s q : ℝ) := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  have ew₀ : (0 : ℝ) < gaRootWError T (gaRootW T s q) := by rw [ewR]; positivity
  clear_value v
  generalize gaRootWError T (gaRootW T s q) = ew at *
  generalize gaRootW T s q = w at *
  generalize √(2 * ((s : ℝ) + √q)) = X at *
  cases y with
  | none =>
    rw [hv]
    simp only [Option.elim]
    rw [pow_succ, show X / 2 * (2 ^ T * 2) = X * 2 ^ T by ring]
    push_cast
    linarith
  | some y =>
    rw [hv]
    simp only [Option.elim]
    have g := truncDiv_err (2 ^ (2 * T)) (d := w) w₀
    set G := truncDiv (2 ^ (2 * T)) w
    have n := nearDiv_err (G * y.num) y.den_pos
    have yd : ((G * y.num : ℤ) : ℝ) / y.den = G * y := by
      have : (y.den : ℝ) ≠ 0 := by exact_mod_cast y.den_nz
      rw [Rat.cast_def y]; push_cast; field_simp
    rw [yd] at n
    push_cast at g ⊢
    rw [two_mul, pow_add] at g big
    generalize (2 : ℝ) ^ T = P at *
    generalize (nearDiv (G * y.num) y.den : ℝ) = o at *
    generalize (G : ℝ) = G at *
    generalize (w : ℝ) = w at *
    generalize (ew : ℝ) = e at *
    -- 1/w within 0.7 of its bound
    have yl : 0 < w - e := by linarith
    have XP : w - e ≤ X * P := by linarith [(abs_le.1 hw).2]
    have G₁ : 0.99 * (P * P / w) ≤ G := by
      have : 100 ≤ P * P / w := by rw [le_div_iff₀ w₀']; linarith
      linarith [(abs_le.1 g).1]
    have k : |P * P / w - 1 / X * P| ≤ 0.7 * (G / P * e / (w / P - e / P)) := by
      have e₁ : P * P / w - 1 / X * P = -(w - X * P) * (P * P / w) / (X * P) := by field_simp; ring
      have e₂ : G / P * e / (w / P - e / P) = G * e / (w - e) := by
        rw [← sub_div]; field_simp
      have q₀ : 0 < P * P / w := by positivity
      rw [e₁, e₂, abs_div, abs_mul, abs_neg, abs_of_pos q₀, abs_of_pos (by positivity : 0 < X * P)]
      have num : 0.69 * e * (P * P / w) ≤ 0.7 * (G * e) := by nlinarith
      calc _ ≤ 0.69 * e * (P * P / w) / (w - e) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hw q₀.le) yl XP
        _ ≤ 0.7 * (G * e) / (w - e) := div_le_div_of_nonneg_right num yl.le
        _ = _ := by ring
    have d₀ : 0 ≤ G / P * e / (w / P - e / P) :=
      (mul_nonneg_iff_of_pos_left (by norm_num)).1 ((abs_nonneg _).trans k)
    generalize G / P * e / (w / P - e / P) = d at *
    have m : |G * y - y / X * P| ≤ (0.7 * d + 1) * |(y : ℝ)| := by
      rw [show G * (y : ℝ) - y / X * P = (G - 1 / X * P) * y by ring, abs_mul]
      gcongr
      exact (abs_sub_le _ (P * P / w) _).trans (by linarith)
    refine (abs_sub_le _ _ _).trans ((add_le_add n m).trans ?_)
    have := abs_nonneg (y : ℝ)
    have := mul_nonneg d₀ this
    nlinarith

/-- **`ga_sqrt_core` states what it computes**, at every precision and for every range of the inputs: with a bound `e`
of at least nine tenths of the exact one, and so with the `double` that the code has. `big` is what the guard bits give,
and where `t2` or the bound of `1/w` fails its test the core returns nothing. -/
theorem gaRootCore_holds {G W : ℕ} {s q : ℚ} (hq : 0 ≤ q) (h : 16 < gaTwice (W + 12 + G) s q)
    (big : (gaRootW (W + 12 + G) s q : ℝ) ≤ 2 ^ (2 * (W + 12 + G)) / 100)
    (small : gaRootWError (W + 12 + G) (gaRootW (W + 12 + G) s q) < gaRootW (W + 12 + G) s q) {y : Option ℚ} {sign : ℤ}
    (hs : sign = 1 ∨ sign = -1) {e : ℚ} (he : 0.9 * (gaRootPart (W + 12 + G) s q y).2 ≤ e) :
    let c := gaRootCore G s q y sign e W
    let w := √(2 * (s + √q))
    c.Holds (sign * y.elim (w / 2) fun y => y / w) ∧ c.error ≤ 2 ^ 60 + 2 := by
  intro c w
  have h := gaRootPart_err hq h big small y
  dsimp only at h
  have he' : 0.9 * ((gaRootPart (W + 12 + G) s q y).2 : ℝ) ≤ e := by
    have : ((0.9 * (gaRootPart (W + 12 + G) s q y).2 : ℚ) : ℝ) ≤ e := Rat.cast_le.2 he
    push_cast at this; norm_num at this ⊢; exact this
  have b := h.trans he'
  change (approxWithin _ _ e).Holds _ ∧ (approxWithin _ _ e).error ≤ _
  refine approxWithin_holds (by exact_mod_cast (abs_nonneg _).trans b) ?_
  have : |((gaRootPart (W + 12 + G) s q y).1 : ℝ)
      - y.elim (w / 2) (fun y => y / w) * 2 ^ (y.elim (W + 12 + G + 1) fun _ => W + 12 + G)| ≤ e := by
    cases y <;> exact b
  generalize (y.elim (w / 2) fun y => y / w) = t at *
  rcases hs with rfl | rfl
  · push_cast; rw [one_mul, one_mul]; exact this
  · push_cast
    tri

theorem gaRootPrincipal_holds {G W : ℕ} {r : ℚ} (hr : 0 ≤ r) {sign : ℤ} (hs : sign = 1 ∨ sign = -1) :
    (gaRootPrincipal G r sign W).Holds (sign * √r) := by
  have h := sqrtQ_err hr (W + 12 + G)
  unfold gaRootPrincipal Approx.Holds
  have e : (2 : ℝ) ^ ((W : ℤ) + 12 + G) = 2 ^ (W + 12 + G) := by norm_cast
  dsimp only
  push_cast
  rw [e, abs_le]
  rcases hs with rfl | rfl <;> push_cast <;> constructor <;> linarith [h.1, h.2]

end Libq

end
