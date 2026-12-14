module

public import Libq.DDReduce
public import Libq.Trig

/-!
# sin and cos of the double-double tier

`trig_reduce`, `lean::sincos` and `full::sincos` (include/q/math/detail/dd.hpp) for |x| ≤ 2^20: with x = n·π/128 + r,
sin(a + r) from the table's sin a and cos a. In every build the values lie within the kernels' bounds.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `inv_pi_by_128` and the parts of π/128. -/
def invPi128 : ℚ := 0x145f306dc9c883 / 2 ^ 47
def piPart : ℕ → ℚ
  | 0 => 0x6487ed5 / 2 ^ 32
  | 1 => 0x110b46 / 2 ^ 56
  | 2 => 0x11a6263 / 2 ^ 84
  | _ => 0x18a2e03707344a / 2 ^ 139

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `trig_reduce`: n, and x − n·π/128. -/
def ddSteps (x : DD α) : ℤ := b.nint (b.rnd (x.hi * (invPi128 : α)))
def ddTrigRest (x : DD α) : DD α :=
  b.ddReduce x (b.ddSteps x) (piPart 0 : α) (piPart 1 : α) (piPart 2 : α) (piPart 3 : α)

/-- The lean kernel's sin r − r.hi, and cos r − 1 + r.hi²/2, in double. -/
def leanSin (r : DD α) : α :=
  let z := b.rnd (r.hi * r.hi)
  b.rnd (b.rnd (r.hi * z) * b.horner b.sinCoef z 3 1 + r.lo)
def leanCos (r : DD α) : α :=
  let z := b.twoProd r.hi r.hi
  b.rnd (b.rnd (z.hi * z.hi) * b.horner b.cosCoef z.hi 3 2 + -b.rnd (r.hi * r.lo + b.rnd (1 / 2 * z.lo)))

/-- `lean_rotate`: x·(1 + h + tc) + y·(rh + ts). -/
def leanRotate (x y : DD α) (rh ts h tc : α) : DD α :=
  let p := b.twoProd y.hi rh
  let q := b.twoProd x.hi h
  let s₁ := b.fastTwoSum x.hi p.hi
  let s₂ := b.fastTwoSum s₁.hi q.hi
  let l := b.rnd (x.lo * h + b.rnd (y.lo * rh + b.rnd (x.lo + b.rnd (p.lo + q.lo))))
  let l := b.rnd (x.hi * tc + l)
  let l := b.rnd (y.hi * ts + l)
  b.fastTwoSum s₂.hi (b.rnd (b.rnd (s₁.lo + s₂.lo) + l))

/-- The table's values at n·π/128 for sin, or for cos a quarter turn on. -/
def trigTable (cosine : Bool) (n : ℤ) : DD α × DD α :=
  if cosine then (b.sinTable (n + 64), ddNeg (b.sinTable n)) else (b.sinTable n, b.sinTable (n + 64))

/-- `lean::sincos`. -/
def leanTrig (cosine : Bool) (x : DD α) : DD α :=
  let r := b.ddTrigRest x
  let t := b.trigTable cosine (b.ddSteps x)
  b.leanRotate t.1 t.2 r.hi (b.leanSin r) (b.rnd (-(1 / 2) * b.rnd (r.hi * r.hi))) (b.leanCos r)

/-- `trig_bound`. -/
def ddTrigBound (Abs Red x : α) : α := b.rnd (b.rnd (Abs + b.prod 30 Red (max 1 |x|)) + 1 / 2 ^ 500)

end Machine

/-! ## The reduction -/

theorem abs_mul_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem piQ_parts : |(piQ 160 : ℚ) / 2 ^ 160 / 128 - (piPart 0 + piPart 1 + piPart 2 + piPart 3)| ≤ 1 / 2 ^ 139 := by
  decide +kernel

theorem pi_parts : Parts (piPart 0 : ℚ) (piPart 1 : ℚ) (piPart 2 : ℚ) (piPart 3 : ℚ) (π / 128) (1.001 / 2 ^ 139) := by
  have h₁ := pi_gt_d6
  have h₂ := pi_lt_d6
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [piPart]; linarith
  · norm_num [piPart]; linarith
  · norm_num [piPart]
  · norm_num [piPart]
  · norm_num [piPart]
  · norm_num [piPart]
  · have e := piQ_parts
    have e' : |((piQ 160 : ℤ) : ℝ) / 2 ^ 160 / 128 - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (piPart 2 : ℚ) + (piPart 3 : ℚ))|
        ≤ 1 / 2 ^ 139 := by have := (Rat.cast_le (K := ℝ)).2 e; push_cast at this; exact this
    have p := piQ_err 160
    have P : (0 : ℝ) < 2 ^ 160 := by positivity
    have q : |π / 128 - ((piQ 160 : ℤ) : ℝ) / 2 ^ 160 / 128| ≤ 1 / 2 ^ 160 := by
      have : π / 128 - ((piQ 160 : ℤ) : ℝ) / 2 ^ 160 / 128 = -(((piQ 160 : ℤ) : ℝ) - π * 2 ^ 160) / 2 ^ 160 / 128 := by
        field_simp; ring
      rw [this, abs_div, abs_div, abs_neg, abs_of_pos P, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
      calc _ ≤ 1 / (2 : ℝ) ^ 160 / 128 := by gcongr
        _ ≤ _ := by norm_num
    calc _ = |(π / 128 - ((piQ 160 : ℤ) : ℝ) / 2 ^ 160 / 128) + (((piQ 160 : ℤ) : ℝ) / 2 ^ 160 / 128
          - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (piPart 2 : ℚ) + (piPart 3 : ℚ)))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / 2 ^ 160 + 1 / 2 ^ 139 := add_le_add q e'
      _ ≤ _ := by norm_num
  · refine le_trans ?_ (div_le_div_of_nonneg_right (by linarith : (3 : ℝ) / 128 ≤ π / 128) (by norm_num))
    norm_num

/-- A product of two integers times a power of two, where both are short. -/
theorem short_double {k m : ℤ} {e : ℤ} (h : |k| * |m| ≤ 2 ^ 53) (he : -1074 ≤ e) : IsDouble ((k : ℝ) * (m * 2 ^ e)) := by
  have := isDouble_of_le (m := k * m) (by rwa [abs_mul]) he
  push_cast at this
  rwa [mul_assoc] at this

/-- **The reduced argument**: within `3.02·U²·max(1, |x|)` of x − n·π/128, which is at most 0.01228. -/
theorem trigRest_err (b : Build) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 2 ^ 20 + 1) :
    (b.ddTrigRest x).Ok ∧ |(b.ddTrigRest x).val - (x.val - b.ddSteps x * (π / 128))| ≤ 3.02 / 2 ^ 106 * max 1 |x.hi|
      ∧ |x.val - b.ddSteps x * (π / 128)| ≤ 0.01228 := by
  have h₁ := pi_gt_d6
  have h₂ := pi_lt_d6
  have C₀ : 0 < π / 128 := by linarith
  have hU := U_val
  have inv : |((invPi128 : ℚ) : ℝ) * (π / 128) - 1| ≤ 2 * U := by
    have near := pi_div_two_near
    have hε : (2 : ℝ) ^ (-109 : ℤ) = 1 / 649037107316853453566312041152512 := by norm_num
    rw [hε] at near
    obtain ⟨n₁, n₂⟩ := abs_le.1 near
    rw [hU, abs_le]
    norm_num [invPi128, piHalfHi, piHalfLo] at *
    constructor <;> linarith
  have q := b.quotient_near (X := x.hi) C₀ inv
  change |x.hi - ((b.ddSteps x : ℤ) : ℝ) * (π / 128)| ≤ _ at q
  set k := b.ddSteps x with hk
  change |x.hi - (k : ℝ) * (π / 128)| ≤ 1 / 2 * (π / 128) + 4 * U * ((|(k : ℝ)| + 1 / 2) * (π / 128)) at q
  have m₁ := le_max_left 1 |x.hi|
  have m₂ := le_max_right 1 |x.hi|
  -- the size of n
  have K : |(k : ℝ)| ≤ 40.75 * |x.hi| + 0.501 := by
    have s := abs_sub_abs_le_abs_sub ((k : ℝ) * (π / 128)) x.hi
    rw [abs_sub_comm, abs_mul, abs_of_pos C₀] at s
    have : |(k : ℝ)| * (π / 128) ≤ |x.hi| + 1 / 2 * (π / 128) + 4 * U * ((|(k : ℝ)| + 1 / 2) * (π / 128)) := by linarith
    have n := abs_nonneg (k : ℝ)
    rw [hU] at this
    by_contra hc
    push Not at hc
    have : 3.141592 / 128 * (0.9999999999999 * |(k : ℝ)| - 0.50000000001) ≤ |x.hi| := by
      refine le_trans ?_ (by nlinarith : π / 128 * (0.9999999999999 * |(k : ℝ)| - 0.50000000001) ≤ |x.hi|)
      have : 0 ≤ 0.9999999999999 * |(k : ℝ)| - 0.50000000001 := by linarith [abs_nonneg x.hi]
      gcongr
    linarith [abs_nonneg x.hi]
  have K' : |k| ≤ 42729472 + 100 := by
    have : |(k : ℝ)| ≤ 42729472 + 100 := by norm_num at hx'; linarith
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have d₀ : IsDouble ((k : ℝ) * (piPart 0 : ℚ)) := by
    have := short_double (k := k) (m := 0x6487ed5) (e := -32)
      (by rw [abs_of_pos (by norm_num : (0 : ℤ) < 0x6487ed5)]; omega) (by norm_num)
    convert this using 2; norm_num [piPart]
  have d₁ : IsDouble ((k : ℝ) * (piPart 1 : ℚ)) := by
    have := short_double (k := k) (m := 0x110b46) (e := -56)
      (by rw [abs_of_pos (by norm_num : (0 : ℤ) < 0x110b46)]; omega) (by norm_num)
    convert this using 2; norm_num [piPart]
  have d₂ : IsDouble ((k : ℝ) * (piPart 2 : ℚ)) := by
    have := short_double (k := k) (m := 0x11a6263) (e := -84)
      (by rw [abs_of_pos (by norm_num : (0 : ℤ) < 0x11a6263)]; omega) (by norm_num)
    convert this using 2; norm_num [piPart]
  obtain ⟨r₁, r₂⟩ := b.ddReduce_err hx pi_parts q d₀ d₁ (δ := 0) (by rw [b.rnd_eq d₂]; simp)
    (by have := η_pos; have := U_pos; positivity)
  refine ⟨r₁, ?_, ?_⟩
  · refine r₂.trans ?_
    rw [UU_val]
    have : |(k : ℝ)| * (1.001 / 2 ^ 139) ≤ (41.26 * max 1 |x.hi|) * (1.001 / 2 ^ 139) := by gcongr; linarith
    linarith
  · have e : x.val - k * (π / 128) = (x.hi - k * (π / 128)) + x.lo := by unfold DD.val; ring
    have s := hx.small
    have K₂ : (|(k : ℝ)| + 1 / 2) * (π / 128) ≤ (42729472 + 101) * (1 / 40) := by
      have : |(k : ℝ)| ≤ 42729472 + 100 := by rw [← Int.cast_abs]; exact_mod_cast K'
      exact mul_le_mul (by linarith) (by linarith) C₀.le (by norm_num)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hU] at q s; linarith

/-! ## The lean kernel -/

/-- What the reduced argument's high part is bounded by. -/
def rDD : ℚ := 1229 / 100000

theorem rDD_val : ((rDD : ℚ) : ℝ) = 0.01229 := by norm_num [rDD]

theorem sinSum_polyFrom (N : ℕ) (r : ℝ) : r * polyFrom (fun k => ((sinA k : ℚ) : ℝ)) (r * r) N 0 = sinSum N r := by
  rw [polyFrom_eq, sinSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zero_add, sinA]; push_cast
  rw [← sq, ← pow_mul, pow_succ]; ring

theorem cosSum_polyFrom (N : ℕ) (r : ℝ) : polyFrom (fun k => ((cosA k : ℚ) : ℝ)) (r * r) N 0 = cosSum N r := by
  rw [polyFrom_eq, cosSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zero_add, cosA]; push_cast
  rw [← sq, ← pow_mul]; ring

/-- The tails' Horner errors, at the rounded square. -/
theorem sinTail_err (b : Build) {z z' : ℝ} (hz : |z| ≤ (rDD ^ 2 : ℚ)) (hz' : |z' - z| ≤ ((squareErr : ℚ) : ℝ) * (rDD ^ 2 : ℚ)) :
    (|polyFrom (fun k => ((sinA k : ℚ) : ℝ)) z 3 1| ≤ 0.16667
      ∧ |b.horner b.sinCoef z' 3 1 - polyFrom (fun k => ((sinA k : ℚ) : ℝ)) z 3 1| ≤ 0.33334 * U)
    ∧ (|polyFrom (fun k => ((sinA k : ℚ) : ℝ)) z 3 3| ≤ 0.0001985
      ∧ |b.horner b.sinCoef z' 3 3 - polyFrom (fun k => ((sinA k : ℚ) : ℝ)) z 3 3| ≤ 0.000397 * U) := by
  have hR : (0 : ℚ) ≤ rDD ^ 2 := by unfold rDD; norm_num
  have hD : (0 : ℚ) ≤ squareErr := by unfold squareErr u; norm_num
  have h := fun j => horner_err b (c := b.sinCoef) (a := sinA) (e := fun k => coefErr (2 * k + 1).factorial) hR hD
    (fun k => coefErr_nonneg _) hz hz' 3 j
  have h₁ := h 1 fun i hi => sinCoef_err b (by omega)
  have h₃ := h 3 fun i hi => sinCoef_err b (by omega)
  have v₁ : (hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) (rDD ^ 2) squareErr 3 1).1 ≤ 16667 / 100000
      ∧ (hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) (rDD ^ 2) squareErr 3 1).2 ≤ 33334 / 100000 * u := by
    decide +kernel
  have v₃ : (hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) (rDD ^ 2) squareErr 3 3).1 ≤ 1985 / 10000000
      ∧ (hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) (rDD ^ 2) squareErr 3 3).2 ≤ 397 / 1000000 * u := by
    decide +kernel
  have cast := fun {x y : ℚ} (h : x ≤ y) => (Rat.cast_le (K := ℝ)).2 h
  have w₁ := cast v₁.1; have w₂ := cast v₁.2; have w₃ := cast v₃.1; have w₄ := cast v₃.2
  rw [Rat.cast_mul, u_cast] at w₂ w₄
  exact ⟨⟨h₁.1.trans (w₁.trans (by norm_num)), h₁.2.trans (w₂.trans (by norm_num))⟩,
    ⟨h₃.1.trans (w₃.trans (by norm_num)), h₃.2.trans (w₄.trans (by norm_num))⟩⟩

theorem cosTail_err (b : Build) {z z' : ℝ} (hz : |z| ≤ (rDD ^ 2 : ℚ)) (hz' : |z' - z| ≤ ((squareErr : ℚ) : ℝ) * (rDD ^ 2 : ℚ)) :
    (|polyFrom (fun k => ((cosA k : ℚ) : ℝ)) z 3 2| ≤ 0.041667
      ∧ |b.horner b.cosCoef z' 3 2 - polyFrom (fun k => ((cosA k : ℚ) : ℝ)) z 3 2| ≤ 0.083335 * U)
    ∧ (|polyFrom (fun k => ((cosA k : ℚ) : ℝ)) z 4 3| ≤ 0.001389
      ∧ |b.horner b.cosCoef z' 4 3 - polyFrom (fun k => ((cosA k : ℚ) : ℝ)) z 4 3| ≤ 0.002778 * U) := by
  have hR : (0 : ℚ) ≤ rDD ^ 2 := by unfold rDD; norm_num
  have hD : (0 : ℚ) ≤ squareErr := by unfold squareErr u; norm_num
  have h := fun n j => horner_err b (c := b.cosCoef) (a := cosA) (e := fun k => coefErr (2 * k).factorial) hR hD
    (fun k => coefErr_nonneg _) hz hz' n j
  have h₁ := h 3 2 fun i hi => cosCoef_err b (by omega)
  have h₃ := h 4 3 fun i hi => cosCoef_err b (by omega)
  have v₁ : (hornerBound cosA (fun k => coefErr (2 * k).factorial) (rDD ^ 2) squareErr 3 2).1 ≤ 41667 / 1000000
      ∧ (hornerBound cosA (fun k => coefErr (2 * k).factorial) (rDD ^ 2) squareErr 3 2).2 ≤ 83335 / 1000000 * u := by
    decide +kernel
  have v₃ : (hornerBound cosA (fun k => coefErr (2 * k).factorial) (rDD ^ 2) squareErr 4 3).1 ≤ 1389 / 1000000
      ∧ (hornerBound cosA (fun k => coefErr (2 * k).factorial) (rDD ^ 2) squareErr 4 3).2 ≤ 2778 / 1000000 * u := by
    decide +kernel
  have cast := fun {x y : ℚ} (h : x ≤ y) => (Rat.cast_le (K := ℝ)).2 h
  have w₁ := cast v₁.1; have w₂ := cast v₁.2; have w₃ := cast v₃.1; have w₄ := cast v₃.2
  rw [Rat.cast_mul, u_cast] at w₂ w₄
  exact ⟨⟨h₁.1.trans (w₁.trans (by norm_num)), h₁.2.trans (w₂.trans (by norm_num))⟩,
    ⟨h₃.1.trans (w₃.trans (by norm_num)), h₃.2.trans (w₄.trans (by norm_num))⟩⟩

/-- sin of a sum whose second part is small: `l` alone, but for `|l|` times the squares. -/
theorem sin_add_small {p l : ℝ} : |sin (p + l) - (sin p + l)| ≤ |l| * (p ^ 2 / 2 + |p| * |l| + l ^ 2) := by
  have s₁ := sin_sub_sinSum 0 l
  have c₁ := cos_sub_cosSum 0 l
  have c₂ := cos_sub_cosSum 0 p
  norm_num [sinSum, cosSum, Finset.sum_range_succ, Nat.factorial] at s₁ c₁ c₂
  have s₂ : |sin p| ≤ |p| := abs_sin_le_abs
  have s₃ : |sin l| ≤ |l| := abs_sin_le_abs
  have e : sin (p + l) - (sin p + l) = sin p * (cos l - 1) + (cos p - 1) * sin l + (sin l - l) := by rw [sin_add]; ring
  have a₁ := abs_mul_le s₂ c₁
  have a₂ := abs_mul_le c₂ s₃
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have L := abs_nonneg l
  have P := abs_nonneg p
  have sq : |l| ^ 2 = l ^ 2 := sq_abs l
  have cube : |l| ^ 3 = |l| * l ^ 2 := by rw [pow_succ, sq]; ring
  rw [cube] at s₁
  have t : |p| * (l ^ 2 / 2) ≤ |l| * (|p| * |l|) := by rw [← sq]; nlinarith [mul_nonneg P (mul_nonneg L L)]
  have t' : 0 ≤ |l| * l ^ 2 := by positivity
  linarith

/-- cos of such a sum. -/
theorem cos_add_small {p l : ℝ} : |cos (p + l) - (cos p - p * l)| ≤ l ^ 2 / 2 + |p| * |l| ^ 3 + |p| ^ 3 / 6 * |l| := by
  have s₁ := sin_sub_sinSum 0 l
  have s₀ := sin_sub_sinSum 0 p
  have c₁ := cos_sub_cosSum 0 l
  norm_num [sinSum, cosSum, Finset.sum_range_succ, Nat.factorial] at s₁ s₀ c₁
  have s₃ : |sin l| ≤ |l| := abs_sin_le_abs
  have e : cos (p + l) - (cos p - p * l) = cos p * (cos l - 1) - (sin p - p) * sin l - p * (sin l - l) := by
    rw [cos_add]; ring
  have a₁ := abs_mul_le (abs_cos_le_one p) c₁
  have a₂ := abs_mul_le s₀ s₃
  have a₃ := abs_mul_le (le_refl |p|) s₁
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  have : 0 ≤ |p| * |l| ^ 3 := by positivity
  linarith

theorem square_dd (b : Build) {p : ℝ} (hp : |p| ≤ 0.01229) :
    |p * p| ≤ (rDD ^ 2 : ℚ) ∧ |b.rnd (p * p) - p * p| ≤ ((squareErr : ℚ) : ℝ) * (rDD ^ 2 : ℚ)
      ∧ ((rDD ^ 2 : ℚ) : ℝ) = 0.0001510441 := by
  have v : ((rDD ^ 2 : ℚ) : ℝ) = 0.0001510441 := by norm_num [rDD]
  have h : |p * p| ≤ (rDD ^ 2 : ℚ) := (abs_mul_le hp hp).trans (le_of_eq (by rw [v]; norm_num))
  refine ⟨h, ?_, v⟩
  have e : ((squareErr : ℚ) : ℝ) = 10001 / 10000 * U := by rw [squareErr, Rat.cast_mul, u_cast]; norm_num
  have h₁ := Build.η_le_U
  have h₂ := b.rnd_err (p * p)
  rw [e, v]; rw [v] at h
  rw [U_val] at *
  linarith

theorem leanSin_err (b : Build) {r : DD ℝ} (hr : r.Ok) (hr' : |r.hi| ≤ 0.01229) :
    |b.leanSin r - (sin r.val - r.hi)| ≤ 2.7e-6 * U ∧ |b.leanSin r| ≤ 2.6e-5 * |r.hi| + 4 * η := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  obtain ⟨z₁, z₂, z₃⟩ := square_dd b hr'
  obtain ⟨⟨g₁, g₂⟩, -⟩ := sinTail_err b z₁ z₂
  have hl := hr.small
  unfold Machine.leanSin
  dsimp only
  set p := r.hi with hp
  set l := r.lo with hl'
  set z := b.rnd (p * p)
  set g := b.horner b.sinCoef z 3 1
  set G := polyFrom (fun k => ((sinA k : ℚ) : ℝ)) (p * p) 3 1 with hG
  have c₁ := b.rnd_err (p * z)
  set c := b.rnd (p * z)
  have e : ((squareErr : ℚ) : ℝ) = 10001 / 10000 * U := by rw [squareErr, Rat.cast_mul, u_cast]; norm_num
  rw [z₃] at z₁ z₂
  rw [e] at z₂
  have P := abs_nonneg p
  have z₄ : |z| ≤ 0.0001510442 := by
    have := abs_sub_abs_le_abs_sub z (p * p); rw [hU] at z₂; linarith
  have g₃ : |g| ≤ 0.166671 := by
    have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
  have pz := abs_mul_le (le_refl |p|) z₄
  have c₂ : |c - p * z| ≤ 0.0001510443 * U * |p| + η := by rw [hU] at *; linarith
  -- the product against p³·G
  have q : |c * g - p * (p * p) * G| ≤ 1.2412e-6 * U ∧ |c * g| ≤ 2.518e-5 * |p| + η := by
    have m₁ := abs_mul_le c₂ g₃
    have m₂ := abs_mul_le (abs_mul_le (le_refl |p|) z₂) g₃
    have m₃ := abs_mul_le (abs_mul_le (le_refl |p|) z₁) g₂
    have m₄ := abs_mul_le pz g₃
    have s₁ : |c * g - p * (p * p) * G| ≤ |(c - p * z) * g| + |p * (z - p * p) * g| + |p * (p * p) * (g - G)| := by
      calc _ = |(c - p * z) * g + p * (z - p * p) * g + p * (p * p) * (g - G)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have s₂ : |c * g| ≤ |(c - p * z) * g| + |p * z * g| := by
      calc _ = |(c - p * z) * g + p * z * g| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at *
    constructor <;> linarith
  have S : p * (p * p) * G = sinSum 4 p - p := by
    rw [← sinSum_polyFrom 4 p, polyFrom, hG, sinA]; push_cast; ring
  have t₁ := sin_sub_sinSum 3 p
  have t₂ : |p| ^ (2 * 3 + 3) / ((2 * 3 + 3).factorial : ℝ) ≤ 1.6e-7 * U := by
    calc _ ≤ (0.01229 : ℝ) ^ (2 * 3 + 3) / ((2 * 3 + 3).factorial : ℝ) := by gcongr
      _ ≤ _ := by rw [hU]; norm_num [Nat.factorial]
  have l₁ : |l| ≤ 0.01229 * U := by rw [hU] at *; linarith
  have a := sin_add_small (p := p) (l := l)
  have a' : |l| * (p ^ 2 / 2 + |p| * |l| + l ^ 2) ≤ 0.01229 * U * 7.5523e-5 := by
    have h₁ : p ^ 2 ≤ 0.0001510441 := by rw [sq]; exact (le_abs_self _).trans z₁
    have h₂ := mul_le_mul hr' l₁ (abs_nonneg _) (by norm_num)
    have h₃ : l ^ 2 ≤ (0.01229 * U) ^ 2 := by rw [← sq_abs]; gcongr
    have h₄ : p ^ 2 / 2 + |p| * |l| + l ^ 2 ≤ 7.5523e-5 := by rw [hU] at h₂ h₃; norm_num at *; linarith
    gcongr
  rw [show p + l = r.val from rfl] at a
  have f := b.rnd_err (c * g + l)
  have f' := abs_add_le (c * g) l
  constructor
  · have split : b.rnd (c * g + l) - (sin r.val - p) = (b.rnd (c * g + l) - (c * g + l)) + (c * g - p * (p * p) * G)
        - (sin p - sinSum 4 p) - (sin r.val - (sin p + l)) := by rw [S]; ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    obtain ⟨q₁, q₂⟩ := q
    rw [hU] at *; linarith
  · have f'' := abs_sub_abs_le_abs_sub (b.rnd (c * g + l)) (c * g + l)
    obtain ⟨q₁, q₂⟩ := q
    rw [hU] at *; linarith

/-- The lean kernel's −r.hi²/2. -/
theorem half_err (b : Build) (z : ℝ) (hz : IsDouble z) : |b.rnd (-(1 / 2) * z) - -(1 / 2) * z| ≤ η := by
  have h := b.rnd_mul_zpow hz.neg (-1)
  rw [zpow_neg_one] at h
  rw [show -(1 / 2) * z = -z * 2⁻¹ by ring]; exact h

theorem leanCos_err (b : Build) {r : DD ℝ} (hr : r.Ok) (hr' : |r.hi| ≤ 0.01229) :
    |b.leanCos r - (cos r.val - 1 - b.rnd (-(1 / 2) * b.rnd (r.hi * r.hi)))| ≤ 1.02e-8 * U ∧ |b.leanCos r| ≤ 1e-9
      ∧ |b.rnd (-(1 / 2) * b.rnd (r.hi * r.hi))| ≤ 0.0062 * |r.hi| + 4 * η := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  obtain ⟨z₁, z₂, z₃⟩ := square_dd b hr'
  obtain ⟨⟨g₁, g₂⟩, -⟩ := cosTail_err b z₁ z₂
  have hl := hr.small
  have half := half_err b (b.rnd (r.hi * r.hi)) (b.rnd_double _)
  obtain ⟨-, w₂, w₃, -, w₅⟩ := b.twoProd_spec hr.hi hr.hi
  unfold Machine.leanCos
  dsimp only
  have zh : (b.twoProd r.hi r.hi).hi = b.rnd (r.hi * r.hi) := rfl
  unfold DD.val at w₃
  rw [zh] at w₃ ⊢
  set p := r.hi with hp
  set l := r.lo with hl'
  set z := b.rnd (p * p)
  set y := (b.twoProd p p).lo
  set h := b.rnd (-(1 / 2) * z)
  set g := b.horner b.cosCoef z 3 2
  set G := polyFrom (fun k => ((cosA k : ℚ) : ℝ)) (p * p) 3 2 with hG
  have c₁ := b.rnd_err (z * z)
  set c := b.rnd (z * z)
  have e : ((squareErr : ℚ) : ℝ) = 10001 / 10000 * U := by rw [squareErr, Rat.cast_mul, u_cast]; norm_num
  rw [z₃] at z₁ z₂
  rw [e] at z₂
  have P := abs_nonneg p
  have z₄ : |z| ≤ 0.0001510442 := by
    have := abs_sub_abs_le_abs_sub z (p * p); rw [hU] at z₂; linarith
  have g₃ : |g| ≤ 0.041668 := by
    have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
  have zz := abs_mul_le z₄ z₄
  have c₂ : |c - z * z| ≤ 2.2815e-8 * U := by rw [hU] at *; linarith
  -- the product against p⁴·G
  have q : |c * g - p * p * (p * p) * G| ≤ 4.76e-9 * U ∧ |c * g| ≤ 9.51e-10 := by
    have m₁ := abs_mul_le c₂ g₃
    have m₂ := abs_mul_le (abs_mul_le z₂ z₄) g₃
    have m₃ := abs_mul_le (abs_mul_le z₁ z₂) g₃
    have m₄ := abs_mul_le (abs_mul_le z₁ z₁) g₂
    have m₅ := abs_mul_le zz g₃
    have s₁ : |c * g - p * p * (p * p) * G| ≤ |(c - z * z) * g| + |(z - p * p) * z * g| + |p * p * (z - p * p) * g|
        + |p * p * (p * p) * (g - G)| := by
      calc _ = |(c - z * z) * g + (z - p * p) * z * g + p * p * (z - p * p) * g + p * p * (p * p) * (g - G)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have s₂ : |c * g| ≤ |(c - z * z) * g| + |z * z * g| := by
      calc _ = |(c - z * z) * g + z * z * g| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at *
    constructor <;> linarith
  have S : p * p * (p * p) * G = cosSum 5 p - 1 + p * p / 2 := by
    rw [← cosSum_polyFrom 5 p, polyFrom, polyFrom, hG, cosA, cosA]
    norm_num [Nat.factorial]; ring
  have t₁ := cos_sub_cosSum 4 p
  have t₂ : |p| ^ (2 * 4 + 2) / ((2 * 4 + 2).factorial : ℝ) ≤ 2e-10 * U := by
    calc _ ≤ (0.01229 : ℝ) ^ (2 * 4 + 2) / ((2 * 4 + 2).factorial : ℝ) := by gcongr
      _ ≤ _ := by rw [hU]; norm_num [Nat.factorial]
  have l₁ : |l| ≤ 0.01229 * U := by rw [hU] at *; linarith
  have a := cos_add_small (p := p) (l := l)
  have a' : l ^ 2 / 2 + |p| * |l| ^ 3 + |p| ^ 3 / 6 * |l| ≤ 3.81e-9 * U := by
    have h₃ : l ^ 2 ≤ (0.01229 * U) ^ 2 := by rw [← sq_abs]; gcongr
    have h₄ : |p| * |l| ^ 3 ≤ 0.01229 * (0.01229 * U) ^ 3 := by gcongr
    have h₅ : |p| ^ 3 / 6 * |l| ≤ 0.01229 ^ 3 / 6 * (0.01229 * U) := by gcongr
    rw [hU] at *; norm_num at *; linarith
  rw [show p + l = r.val from rfl] at a
  -- the low parts
  have pl := abs_mul_le hr' l₁
  have n₁ := b.rnd_err (1 / 2 * y)
  set n := b.rnd (1 / 2 * y)
  have y₁ : |1 / 2 * y| ≤ 1 / 2 * |y| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have n₂ := abs_sub_abs_le_abs_sub n (1 / 2 * y)
  have m₁ := b.rnd_err (p * l + n)
  set m := b.rnd (p * l + n)
  have m₂ := abs_add_le (p * l) n
  have m₃ := abs_sub_abs_le_abs_sub m (p * l + n)
  have m₄ : |m - (p * l + 1 / 2 * y)| ≤ 1e-12 * U ∧ |m| ≤ 2.5e-4 * U := by
    have : |m - (p * l + 1 / 2 * y)| ≤ |m - (p * l + n)| + |n - 1 / 2 * y| := by
      calc _ = |(m - (p * l + n)) + (n - 1 / 2 * y)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at *
    constructor <;> linarith
  have f := b.rnd_err (c * g + -m)
  have f' := abs_add_le (c * g) (-m)
  rw [abs_neg] at f'
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨m₅, m₆⟩ := m₄
  refine ⟨?_, ?_, ?_⟩
  · have split : b.rnd (c * g + -m) - (cos r.val - 1 - h) = (b.rnd (c * g + -m) - (c * g + -m))
        + (c * g - p * p * (p * p) * G) + (h - -(1 / 2) * z) + -(1 / 2) * (z + y - p * p) - (m - (p * l + 1 / 2 * y))
        - (cos p - cosSum 5 p) - (cos r.val - (cos p - p * l)) := by rw [S]; ring
    rw [split]
    have k₁ := abs_sub ((b.rnd (c * g + -m) - (c * g + -m)) + (c * g - p * p * (p * p) * G) + (h - -(1 / 2) * z)
      + -(1 / 2) * (z + y - p * p) - (m - (p * l + 1 / 2 * y)) - (cos p - cosSum 5 p)) (cos r.val - (cos p - p * l))
    have k₂ := abs_sub ((b.rnd (c * g + -m) - (c * g + -m)) + (c * g - p * p * (p * p) * G) + (h - -(1 / 2) * z)
      + -(1 / 2) * (z + y - p * p) - (m - (p * l + 1 / 2 * y))) (cos p - cosSum 5 p)
    have k₃ := abs_sub ((b.rnd (c * g + -m) - (c * g + -m)) + (c * g - p * p * (p * p) * G) + (h - -(1 / 2) * z)
      + -(1 / 2) * (z + y - p * p)) (m - (p * l + 1 / 2 * y))
    have k₄ := abs_add_le ((b.rnd (c * g + -m) - (c * g + -m)) + (c * g - p * p * (p * p) * G) + (h - -(1 / 2) * z))
      (-(1 / 2) * (z + y - p * p))
    have k₅ := abs_add_le ((b.rnd (c * g + -m) - (c * g + -m)) + (c * g - p * p * (p * p) * G)) (h - -(1 / 2) * z)
    have k₆ := abs_add_le (b.rnd (c * g + -m) - (c * g + -m)) (c * g - p * p * (p * p) * G)
    rw [abs_mul (-(1 / 2) : ℝ), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at k₄
    have ηs : 10 * η ≤ 1e-12 * U := by rw [hU] at *; linarith
    rw [hU] at f q₁ m₅ m₆ t₂ a' ηs ⊢
    linarith only [k₁, k₂, k₃, k₄, k₅, k₆, f, f', q₁, q₂, m₅, m₆, t₁, t₂, a, a', half, w₃, ηs, hη]
  · have f'' := abs_sub_abs_le_abs_sub (b.rnd (c * g + -m)) (c * g + -m)
    rw [hU] at *; linarith
  · have zp : |z| ≤ 0.0123 * |p| + η := by
      have h₁ := b.rnd_err (p * p)
      have h₂ := abs_sub_abs_le_abs_sub z (p * p)
      have h₃ := abs_mul_le hr' (le_refl |p|)
      rw [hU] at h₁; linarith
    have h₁ := abs_sub_abs_le_abs_sub h (-(1 / 2) * z)
    rw [abs_mul (-(1 / 2) : ℝ), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h₁
    linarith

/-- One rounded sum: its error and its size. -/
theorem step_err (b : Build) {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |b.rnd (x + y) - (x + y)| ≤ U * (X + Y) + η ∧ |b.rnd (x + y)| ≤ (1 + U) * (X + Y) + η := by
  have h₁ := b.rnd_err (x + y)
  have h₂ := (abs_add_le x y).trans (add_le_add hx hy)
  have h₃ := abs_sub_abs_le_abs_sub (b.rnd (x + y)) (x + y)
  have h₄ : U * |x + y| ≤ U * (X + Y) := by have := U_pos; gcongr
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- **The rotation**: the two high products are error-free, and the low parts round below them. -/
theorem leanRotate_err (b : Build) {x y : DD ℝ} {A B rh ts h tc : ℝ} (hx : x.Near A (1.0001 / 2 ^ 105))
    (hy : y.Near B (1.0001 / 2 ^ 105)) (hA : |A| ≤ 1) (hB : |B| ≤ 1)
    (hz : (x = ⟨0, 0⟩ ∧ A = 0 ∧ 0.9 ≤ |B|) ∨ 0.0245 ≤ |A|) (d₁ : IsDouble rh) (d₂ : IsDouble h)
    (h₁ : |rh| ≤ 0.01229) (h₂ : |ts| ≤ 2.6e-5 * |rh| + 4 * η) (h₃ : |h| ≤ 0.0062 * |rh| + 4 * η) (h₄ : |tc| ≤ 1e-9) :
    (b.leanRotate x y rh ts h tc).Ok
      ∧ |(b.leanRotate x y rh ts h tc).val - (A * (1 + h + tc) + B * (rh + ts))| ≤ 1e-6 * U := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have hs := Build.η_le_slack
  have R := abs_nonneg rh
  have x₁ : |x.hi| ≤ 1.00001 := (hx.hi_le hA).trans (by norm_num)
  have y₁ : |y.hi| ≤ 1.00001 := (hy.hi_le hB).trans (by norm_num)
  have x₂ : |x.lo| ≤ 1.00001 * U := by have := hx.ok.small; rw [hU] at *; linarith
  have y₂ : |y.lo| ≤ 1.00001 * U := by have := hy.ok.small; rw [hU] at *; linarith
  have h₂' : |ts| ≤ 3.196e-7 := by rw [hU] at hη'; linarith
  have h₃' : |h| ≤ 7.63e-5 := by rw [hU] at hη'; linarith
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hy.ok.hi d₁
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := b.twoProd_spec hx.ok.hi d₂
  have yr := abs_mul_le y₁ (le_refl |rh|)
  have xh := abs_mul_le x₁ h₃'
  unfold Machine.leanRotate
  dsimp only
  set p := b.twoProd y.hi rh with hp
  set q := b.twoProd x.hi h with hq
  have p₆ := abs_sub_abs_le_abs_sub p.hi (y.hi * rh)
  have q₆ := abs_sub_abs_le_abs_sub q.hi (x.hi * h)
  have p₇ : |p.hi| ≤ 0.0123 := by rw [hU] at *; linarith
  have q₇ : |q.hi| ≤ 7.7e-5 := by rw [hU] at *; linarith
  -- the high sums
  have l₁ : Leads x.hi p.hi := by
    rcases hz with ⟨e, -, -⟩ | h
    · exact .inr (.inl (by rw [e]))
    · have := hx.le_hi h
      exact .inl (by norm_num at *; linarith)
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hx.ok.hi p₁ l₁
  have s₄ := (b.sum_err hx.ok.hi p₁).1
  rw [← s₃] at s₄
  set s := b.fastTwoSum x.hi p.hi
  have s₅ := abs_add_le x.hi p.hi
  have s₆ := abs_sub_abs_le_abs_sub s.hi (x.hi + p.hi)
  have s₇ := s₁.small
  have q₀ : x = ⟨0, 0⟩ → q = ⟨0, 0⟩ := fun e => by rw [hq, e]; simp [Machine.twoProd, b.rnd_zero]
  have far : 0.0245 ≤ |A| → 0.0121 ≤ |s.hi| := fun h => by
    have a := hx.le_hi h
    have : |x.hi| ≤ |x.hi + p.hi| + |p.hi| := by
      calc |x.hi| = |(x.hi + p.hi) - p.hi| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have c := abs_sub_abs_le_abs_sub (x.hi + p.hi) s.hi
    rw [abs_sub_comm] at c
    rw [hU] at s₄; norm_num at *; linarith
  have l₂ : Leads s.hi q.hi := by
    rcases hz with ⟨e, -, -⟩ | h
    · rw [q₀ e]; exact .inl (by simp)
    · have := far h
      exact .inl (by linarith)
  obtain ⟨t₁, t₂, t₃⟩ := b.fastTwoSum_spec s₁.hi q₁ l₂
  have t₄ := (b.sum_err s₁.hi q₁).1
  rw [← t₃] at t₄
  set t := b.fastTwoSum s.hi q.hi
  have t₅ := abs_add_le s.hi q.hi
  have t₆ := abs_sub_abs_le_abs_sub t.hi (s.hi + q.hi)
  have t₇ := t₁.small
  -- the low sums
  have b₀ : |p.lo| ≤ 0.0123 * U := by rw [hU] at *; linarith
  have b₁ : |q.lo| ≤ 7.7e-5 * U := by rw [hU] at *; linarith
  obtain ⟨c₀, e₀⟩ := step_err b b₀ b₁
  set a₀ := b.rnd (p.lo + q.lo)
  have e₀ : |a₀| ≤ 0.0125 * U := e₀.trans (by rw [hU] at *; linarith)
  obtain ⟨c₁, e₁⟩ := step_err b x₂ e₀
  set a₁ := b.rnd (x.lo + a₀)
  have e₁ : |a₁| ≤ 1.013 * U := e₁.trans (by rw [hU] at *; linarith)
  obtain ⟨c₂, e₂⟩ := step_err b (abs_mul_le y₂ h₁) e₁
  set a₂ := b.rnd (y.lo * rh + a₁)
  have e₂ : |a₂| ≤ 1.026 * U := e₂.trans (by rw [hU] at *; linarith)
  obtain ⟨c₃, e₃⟩ := step_err b (abs_mul_le x₂ h₃') e₂
  set a₃ := b.rnd (x.lo * h + a₂)
  have e₃ : |a₃| ≤ 1.027 * U := e₃.trans (by rw [hU] at *; linarith)
  obtain ⟨c₄, e₄⟩ := step_err b (abs_mul_le x₁ h₄) e₃
  set a₄ := b.rnd (x.hi * tc + a₃)
  have e₄ : |a₄| ≤ 1.001e-9 := e₄.trans (by rw [hU] at *; linarith)
  obtain ⟨c₅, e₅⟩ := step_err b (abs_mul_le y₁ h₂') e₄
  set a₅ := b.rnd (y.hi * ts + a₄)
  have e₅ : |a₅| ≤ 3.207e-7 := e₅.trans (by rw [hU] at *; linarith)
  have b₆ : |s.lo| ≤ 1.0125 * U := by rw [hU] at *; linarith
  have b₇ : |t.lo| ≤ 1.0126 * U := by rw [hU] at *; linarith
  obtain ⟨c₆, e₆⟩ := step_err b b₆ b₇
  set a₆ := b.rnd (s.lo + t.lo)
  have e₆ : |a₆| ≤ 2.03 * U := e₆.trans (by rw [hU] at *; linarith)
  obtain ⟨c₇, e₇⟩ := step_err b e₆ e₅
  have l₃ : Leads t.hi (b.rnd (a₆ + a₅)) := by
    refine Build.leads_of ?_
    have k := abs_sub_abs_le_abs_sub (s.hi + q.hi) t.hi
    rw [abs_sub_comm] at k
    rcases hz with ⟨e, -, B₁⟩ | h
    · -- the table's 0: everything is as small as rh
      have x₀ : x.hi = 0 := by rw [e]
      have x₀' : x.lo = 0 := by rw [e]
      have qz := q₀ e
      have yh := hy.le_hi B₁
      have yh' : 0.89 * |rh| ≤ |y.hi * rh| := by
        rw [abs_mul]; gcongr; refine le_trans ?_ yh; norm_num
      have k₁ := abs_sub_abs_le_abs_sub (y.hi * rh) p.hi
      rw [abs_sub_comm] at k₁
      have k₂ := abs_sub_abs_le_abs_sub (x.hi + p.hi) s.hi
      rw [abs_sub_comm] at k₂
      rw [x₀, zero_add] at k₂ s₄
      have q₈ : q.hi = 0 := by rw [qz]
      have q₉ : q.lo = 0 := by rw [qz]
      rw [q₈, add_zero] at k t₄
      have z₁ : |q.lo| ≤ 0 := by rw [q₉]; simp
      have z₂ : |x.lo| ≤ 0 := by rw [x₀']; simp
      have z₃ : |x.lo * h| ≤ 0 := by rw [x₀', zero_mul]; simp
      have z₄ : |x.hi * tc| ≤ 0 := by rw [x₀, zero_mul]; simp
      have f₀ := (step_err b p₅ z₁).2
      have f₁ := (step_err b z₂ f₀).2
      have f₂ := (step_err b (abs_mul_le y₂ (le_refl |rh|)) f₁).2
      have f₃ := (step_err b z₃ f₂).2
      have f₄ := (step_err b z₄ f₃).2
      have f₅ := (step_err b (abs_mul_le y₁ h₂) f₄).2
      have f₆ := (step_err b s₁.small t₁.small).2
      have f₇ := (step_err b f₆ f₅).2
      refine f₇.trans ?_
      rw [x₀, zero_add] at s₅ s₆
      rw [q₈, add_zero] at t₅ t₆
      rw [hU] at *
      linarith only [k, k₁, k₂, t₄, s₄, p₄, yh', yr, s₆, t₆, p₆, hη, hs, R]
    · have := far h
      have k₂ : |s.hi| ≤ |s.hi + q.hi| + |q.hi| := by
        calc |s.hi| = |(s.hi + q.hi) - q.hi| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have := Build.slack_pos
      refine e₇.trans ?_
      rw [hU] at *; linarith
  obtain ⟨r₁, r₂⟩ := b.fastTwoSum_rnd t₁.hi l₃
  refine ⟨r₁, ?_⟩
  rw [r₂]
  have m₁ := abs_mul_le x₂ h₄
  have m₂ := abs_mul_le y₂ h₂'
  have m₃ : |(x.val - A) * (1 + h + tc)| ≤ 1.0001 / 2 ^ 105 * 1.0001 := by
    refine abs_mul_le hx.err ((abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_))
    rw [abs_one]; linarith
  have m₄ : |(y.val - B) * (rh + ts)| ≤ 1.0001 / 2 ^ 105 * 0.0123 := by
    refine abs_mul_le hy.err ((abs_add_le _ _).trans ?_); linarith
  have split : t.hi + b.rnd (a₆ + a₅) - (A * (1 + h + tc) + B * (rh + ts))
      = (b.rnd (a₆ + a₅) - (a₆ + a₅)) + (a₆ - (s.lo + t.lo)) + (a₅ - (y.hi * ts + a₄)) + (a₄ - (x.hi * tc + a₃))
        + (a₃ - (x.lo * h + a₂)) + (a₂ - (y.lo * rh + a₁)) + (a₁ - (x.lo + a₀)) + (a₀ - (p.lo + q.lo))
        + (p.val - y.hi * rh) + (q.val - x.hi * h) - x.lo * tc - y.lo * ts + (x.val - A) * (1 + h + tc)
        + (y.val - B) * (rh + ts) := by
    unfold DD.val at *; linear_combination s₂ + t₂
  rw [split]
  have tri : ∀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ d₁ d₂ d₃ d₄ d₅ : ℝ,
      |c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈ + c₉ + d₁ - d₂ - d₃ + d₄ + d₅| ≤ |c₁| + |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + |c₇|
        + |c₈| + |c₉| + |d₁| + |d₂| + |d₃| + |d₄| + |d₅| := fun c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ d₁ d₂ d₃ d₄ d₅ => by
    rw [abs_le]
    constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄, le_abs_self c₅, le_abs_self c₆,
      le_abs_self c₇, le_abs_self c₈, le_abs_self c₉, le_abs_self d₁, le_abs_self d₂, le_abs_self d₃, le_abs_self d₄,
      le_abs_self d₅, neg_le_abs c₁, neg_le_abs c₂, neg_le_abs c₃, neg_le_abs c₄, neg_le_abs c₅, neg_le_abs c₆,
      neg_le_abs c₇, neg_le_abs c₈, neg_le_abs c₉, neg_le_abs d₁, neg_le_abs d₂, neg_le_abs d₃, neg_le_abs d₄,
      neg_le_abs d₅]
  refine (tri _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [hU] at *
  linarith only [c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, p₃, q₃, m₁, m₂, m₃, m₄, hη, hη']

/-- The table's values are the sine and cosine of the reduction's step. -/
theorem trigTable_near (b : Build) (cosine : Bool) (n : ℤ) :
    let a := n * (π / 128) + (if cosine then 1 else 0) * (π / 2)
    (b.trigTable cosine n).1.Near (sin a) (1.0001 / 2 ^ 105) ∧ (b.trigTable cosine n).2.Near (cos a) (1.0001 / 2 ^ 105)
      ∧ (((b.trigTable cosine n).1 = ⟨0, 0⟩ ∧ sin a = 0 ∧ 0.9 ≤ |cos a|) ∨ 0.0245 ≤ |sin a|) := by
  have quarter : sin (((n + 64 : ℤ) : ℝ) * (π / 128)) = cos (n * (π / 128)) := by
    rw [← sin_add_pi_div_two]; congr 1; push_cast; ring
  have one : ∀ a : ℝ, sin a = 0 → 0.9 ≤ |cos a| := fun a h => by
    have := sin_sq_add_cos_sq a
    rw [h] at this
    have : |cos a| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith
    rw [this]; norm_num
  obtain ⟨s₁, s₂⟩ := sinTable_near b n
  obtain ⟨c₁, c₂⟩ := sinTable_near b (n + 64)
  rw [quarter] at c₁ c₂
  unfold Machine.trigTable
  cases cosine
  · simp only [Bool.false_eq_true, ite_false, zero_mul, add_zero]
    refine ⟨s₁, c₁, s₂.imp (fun h => ⟨h.1, h.2, one _ h.2⟩) id⟩
  · simp only [ite_true, one_mul, sin_add_pi_div_two, cos_add_pi_div_two]
    refine ⟨c₁, s₁.neg, c₂.imp (fun h => ⟨h.1, h.2, ?_⟩) id⟩
    have := one (n * (π / 128) + π / 2) (by rw [sin_add_pi_div_two]; exact h.2)
    rwa [cos_add_pi_div_two] at this

/-- The reduced argument as the kernels take it. -/
theorem trigRest_size (b : Build) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 2 ^ 20 + 1) :
    |(b.ddTrigRest x).hi| ≤ 0.01229 ∧ |(b.ddTrigRest x).val| ≤ 0.012281 := by
  obtain ⟨r₁, r₂, r₃⟩ := trigRest_err b hx hx'
  have m : max 1 |x.hi| ≤ 2 ^ 20 + 1 := max_le (by norm_num) hx'
  have h₁ := r₁.hi_le
  have h₂ := abs_sub_abs_le_abs_sub (b.ddTrigRest x).val (x.val - b.ddSteps x * (π / 128))
  have h₃ : 3.02 / 2 ^ 106 * max 1 |x.hi| ≤ 1e-20 := by
    calc _ ≤ 3.02 / 2 ^ 106 * ((2 : ℝ) ^ 20 + 1) := by gcongr
      _ ≤ _ := by norm_num
  rw [U_val] at h₁
  constructor <;> linarith

/-- The result against sin of the argument, once the rest is as close as `e` to sin of the reduced one. -/
theorem trig_shift {x r v a e d : ℝ} (h : |v - sin (a + r)| ≤ e) (hd : |r - x| ≤ d) : |v - sin (a + x)| ≤ e + d := by
  have : |sin (a + r) - sin (a + x)| ≤ |r - x| := by
    convert abs_sin_sub_sin_le (a + r) (a + x) using 2; ring
  calc |v - sin (a + x)| = |(v - sin (a + r)) + (sin (a + r) - sin (a + x))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **The lean kernel**: within `4.12e-22` and the reduction's error, in every build. -/
theorem leanTrig_err (b : Build) (cosine : Bool) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 2 ^ 20 + 1) :
    (b.leanTrig cosine x).Ok ∧ |(b.leanTrig cosine x).val - sin (x.val + (if cosine then 1 else 0) * (π / 2))|
      ≤ 4.12e-22 + 3.02 / 2 ^ 106 * max 1 |x.hi| := by
  obtain ⟨r₁, r₂, -⟩ := trigRest_err b hx hx'
  obtain ⟨s₁, -⟩ := trigRest_size b hx hx'
  obtain ⟨t₁, t₂, t₃⟩ := trigTable_near b cosine (b.ddSteps x)
  set a := b.ddSteps x * (π / 128) + (if cosine then 1 else 0) * (π / 2) with ha
  obtain ⟨p₁, p₂⟩ := leanSin_err b r₁ s₁
  obtain ⟨q₁, q₂, q₃⟩ := leanCos_err b r₁ s₁
  obtain ⟨o₁, o₂⟩ := leanRotate_err b t₁ t₂ (abs_sin_le_one _) (abs_cos_le_one _) t₃ r₁.hi (b.rnd_double _) s₁ p₂ q₃ q₂
  refine ⟨o₁, ?_⟩
  have e : x.val + (if cosine then 1 else 0) * (π / 2) = a + (x.val - b.ddSteps x * (π / 128)) := by rw [ha]; ring
  rw [e]
  refine trig_shift ?_ r₂
  change |(b.leanTrig cosine x).val - _| ≤ _ at o₂
  set v := (b.leanTrig cosine x).val
  set r := b.ddTrigRest x
  set h := b.rnd (-(1 / 2) * b.rnd (r.hi * r.hi))
  have m₁ := abs_mul_le (abs_sin_le_one a) q₁
  have m₂ := abs_mul_le (abs_cos_le_one a) p₁
  have split : v - sin (a + r.val) = (v - (sin a * (1 + h + b.leanCos r) + cos a * (r.hi + b.leanSin r)))
      + sin a * (b.leanCos r - (cos r.val - 1 - h)) + cos a * (b.leanSin r - (sin r.val - r.hi)) := by
    rw [sin_add]; ring
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [U_val] at *; linarith

end Libq
