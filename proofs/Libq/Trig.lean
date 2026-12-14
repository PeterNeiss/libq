module

public import Libq.Determinism
public import Libq.Horner
public import Libq.Taylor
public import Mathlib.Tactic.IntervalCases

/-!
# sin and cos of the double tier

`trig_k` and `reduce_quadrant` (include/q/math/detail/fp.hpp), for arguments up to 2^20 and every polynomial size that the
tier uses: in every build the value lies within its bound of sin or cos. So `fp_decide` may take it.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `two_over_pi`. -/
def twoOverPi : ℚ := 0x145f306dc9c883 / 2 ^ 53

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `sin_c` and `cos_c`: coefficient `k`, rounded once. -/
def sinCoef (k : ℕ) : α := b.rnd ((-1) ^ k / (2 * k + 1).factorial)
def cosCoef (k : ℕ) : α := b.rnd ((-1) ^ k / (2 * k).factorial)

/-- `reduce_quadrant`: `k = round(x·2/π)` and `x - k·π/2`. -/
def quarter (x : α) : ℤ := b.nint (b.rnd (x * (twoOverPi : α)))
def reduced (x : α) : α :=
  b.rnd (-(b.quarter x : α) * (piHalfLo : α) + b.rnd (-(b.quarter x : α) * (piHalfHi : α) + x))

/-- `sin_poly` and `cos_poly`. -/
def sinPoly (N : ℕ) (r : α) : α := b.rnd (r * b.horner b.sinCoef (b.rnd (r * r)) N 0)
def cosPoly (N : ℕ) (r : α) : α := b.horner b.cosCoef (b.rnd (r * r)) N 0

/-- `trig_k::quadrant`: sin for `shift` 0, cos for 1. -/
def trig (NS NC : ℕ) (shift : ℤ) (x : α) : α :=
  let r := b.reduced x
  let q := (b.quarter x + shift) % 4
  let p := if q % 2 = 1 then b.cosPoly NC r else b.sinPoly NS r
  if 2 ≤ q then -p else p

/-- Its bound, `Rel·|v| + AbsX·max(1, |x|) + tiny`. -/
def trigBound (Rel AbsX v x : α) : α :=
  b.rnd (b.rnd (b.prod 10 Rel |v| + b.prod 11 AbsX (max 1 |x|)) + 1 / 2 ^ 500)

/-- What `fp_attempt` adds for an input that is not a double exactly: `input_rel` of it, times the slope 1. -/
def inputBound (bound x : α) : α := b.rnd (bound + b.prod 12 (1 / 2 ^ 50) |x|)
end Machine

/-! ## Its bound, in exact rationals -/

/-- `r_trig` and its square. -/
def rTrig : ℚ := 0x19220 / 2 ^ 17
def zTrig : ℚ := rTrig ^ 2

def sinA (k : ℕ) : ℚ := (-1) ^ k / (2 * k + 1).factorial
def cosA (k : ℕ) : ℚ := (-1) ^ k / (2 * k).factorial
/-- The relative error of a coefficient `±1/den`: none where `den` is a power of two. -/
def coefErr (den : ℕ) : ℚ := if den = 2 ^ den.log2 then 0 else u
/-- The square's relative rounding, with the second order. -/
def squareErr : ℚ := 10001 / 10000 * u

/-- Horner's error and the first omitted term. -/
def sinPolyErr (N : ℕ) : ℚ :=
  (hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) zTrig squareErr N 0).2 + zTrig ^ N / (2 * N + 1).factorial
def cosPolyErr (N : ℕ) : ℚ :=
  (hornerBound cosA (fun k => coefErr (2 * k).factorial) zTrig squareErr N 0).2 + zTrig ^ N / (2 * N).factorial

/-- `sin_min` and `cos_min`. -/
def sinMin : ℚ := 1 - zTrig / 6
def cosMin : ℚ := 1 - zTrig / 2 + zTrig ^ 2 / 24 - zTrig ^ 3 / 720

/-- `trig_k::Rel`, before `up`. -/
def trigRel (NS NC : ℕ) : ℚ :=
  max (sinPolyErr NS / sinMin + u + u / sinMin) (cosPolyErr NC / cosMin + u * zTrig / cosMin)

/-! ## The coefficients -/

theorem coefErr_nonneg (n : ℕ) : 0 ≤ coefErr n := by unfold coefErr u; split_ifs <;> norm_num

theorem coef_err (b : Build) (k : ℕ) {den : ℕ} (hd : 0 < den) (hd' : den < 2 ^ 64) :
    |b.rnd ((-1) ^ k / den) - ((-1) ^ k / den : ℝ)| ≤ (coefErr den : ℚ) * |((-1) ^ k / den : ℝ)| := by
  have hd₀ : (0 : ℝ) < den := by exact_mod_cast hd
  have habs : |((-1) ^ k / den : ℝ)| = 1 / den := by rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hd₀]
  unfold coefErr
  split_ifs with h
  · have hl : den.log2 < 64 := (Nat.log2_lt hd.ne').2 hd'
    have : IsDouble ((-1) ^ k / den : ℝ) := by
      refine ⟨(-1) ^ k, -(den.log2 : ℤ), by rw [abs_pow, abs_neg, abs_one, one_pow]; norm_num, by omega, ?_⟩
      have e : (den : ℝ) = 2 ^ den.log2 := by exact_mod_cast h
      rw [zpow_neg, zpow_natCast, ← e]; push_cast; ring
    rw [b.rnd_eq this]; simp
  · rw [u_cast]
    refine b.rnd_err_normal ?_
    rw [habs, le_div_iff₀ hd₀, zpow_neg, inv_mul_le_iff₀ (by positivity), mul_one]
    have : (den : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd'.le
    refine this.trans ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem sinCoef_err (b : Build) {k : ℕ} (hk : k < 10) :
    |b.sinCoef k - (sinA k : ℚ)| ≤ (coefErr (2 * k + 1).factorial : ℚ) * |((sinA k : ℚ) : ℝ)| := by
  have h := coef_err b k (Nat.factorial_pos (2 * k + 1)) (lt_of_le_of_lt (Nat.factorial_le (by omega : 2 * k + 1 ≤ 19))
    (by decide +kernel))
  unfold sinA Machine.sinCoef; push_cast; exact h

theorem cosCoef_err (b : Build) {k : ℕ} (hk : k < 10) :
    |b.cosCoef k - (cosA k : ℚ)| ≤ (coefErr (2 * k).factorial : ℚ) * |((cosA k : ℚ) : ℝ)| := by
  have h := coef_err b k (Nat.factorial_pos (2 * k)) (lt_of_le_of_lt (Nat.factorial_le (by omega : 2 * k ≤ 19))
    (by decide +kernel))
  unfold cosA Machine.cosCoef; push_cast; exact h

/-! ## The polynomials -/

theorem rTrig_val : ((rTrig : ℚ) : ℝ) = 102944 / 131072 := by norm_num [rTrig]
theorem zTrig_val : ((zTrig : ℚ) : ℝ) = (102944 / 131072) ^ 2 := by rw [zTrig, Rat.cast_pow, rTrig_val]

theorem sq_le {r : ℝ} (hr : |r| ≤ rTrig) : |r * r| ≤ ((zTrig : ℚ) : ℝ) := by
  rw [abs_mul, zTrig_val, ← sq]
  rw [rTrig_val] at hr
  gcongr

/-- The rounded square, as Horner's rule takes it. -/
theorem square_err (b : Build) {r : ℝ} (hr : |r| ≤ rTrig) :
    |b.rnd (r * r) - r * r| ≤ ((squareErr : ℚ) : ℝ) * ((zTrig : ℚ) : ℝ) := by
  have h := sq_le hr
  have e : ((squareErr : ℚ) : ℝ) = 10001 / 10000 * U := by rw [squareErr, Rat.cast_mul, u_cast]; norm_num
  have := Build.η_le_U
  have := b.rnd_err (r * r)
  have hz := zTrig_val
  rw [e, hz]; rw [hz] at h
  rw [U_val] at *
  linarith

/-- `sin_poly` before its last product: `r` times the polynomial errs by at most `|r|·sinPolyErr N`. -/
theorem sinPoly_err (b : Build) {N : ℕ} (h₁ : 1 ≤ N) (h₂ : N ≤ 9) {r : ℝ} (hr : |r| ≤ rTrig) :
    |r * b.horner b.sinCoef (b.rnd (r * r)) N 0 - sin r| ≤ |r| * ((sinPolyErr N : ℚ) : ℝ) := by
  have hz := sq_le hr
  have hZ : (0 : ℚ) ≤ zTrig := by unfold zTrig; positivity
  obtain ⟨-, h⟩ := horner_err b (a := sinA) (e := fun k => coefErr (2 * k + 1).factorial) hZ
    (by unfold squareErr u; norm_num) (fun k => coefErr_nonneg _) hz (square_err b hr) N 0
    (fun i hi => by rw [zero_add]; exact sinCoef_err b (by omega))
  have e : r * polyFrom (fun k => ((sinA k : ℚ) : ℝ)) (r * r) N 0 = sinSum N r := by
    rw [polyFrom_eq, sinSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zero_add, sinA]; push_cast
    rw [← sq, ← pow_mul, pow_succ]; ring
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have t := sin_sub_sinSum n r
  have t' : |r| ^ (2 * n + 3) / (2 * n + 3).factorial ≤ |r| * (((zTrig : ℚ) : ℝ) ^ (n + 1) / (2 * n + 3).factorial) := by
    rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring, pow_succ, pow_mul, mul_comm, mul_div_assoc]
    have : |r| ^ 2 ≤ ((zTrig : ℚ) : ℝ) := by rw [sq, ← abs_mul]; exact hz
    gcongr
  set g := b.horner b.sinCoef (b.rnd (r * r)) (n + 1) 0
  set p := polyFrom (fun k => ((sinA k : ℚ) : ℝ)) (r * r) (n + 1) 0
  calc |r * g - sin r| = |r * (g - p) - (sin r - sinSum (n + 1) r)| := by rw [← e]; congr 1; ring
    _ ≤ |r * (g - p)| + |sin r - sinSum (n + 1) r| := abs_sub _ _
    _ ≤ |r| * ((hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) zTrig squareErr (n + 1) 0).2 : ℚ)
        + |r| * (((zTrig : ℚ) : ℝ) ^ (n + 1) / (2 * n + 3).factorial) := by
      rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg r)) (t.trans t')
    _ = _ := by
      rw [sinPolyErr, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]; push_cast; ring

theorem cosPoly_err (b : Build) {N : ℕ} (h₁ : 1 ≤ N) (h₂ : N ≤ 10) {r : ℝ} (hr : |r| ≤ rTrig) :
    |b.cosPoly N r - cos r| ≤ ((cosPolyErr N : ℚ) : ℝ) := by
  have hz := sq_le hr
  have hZ : (0 : ℚ) ≤ zTrig := by unfold zTrig; positivity
  obtain ⟨-, h⟩ := horner_err b (a := cosA) (e := fun k => coefErr (2 * k).factorial) hZ
    (by unfold squareErr u; norm_num) (fun k => coefErr_nonneg _) hz (square_err b hr) N 0
    (fun i hi => by rw [zero_add]; exact cosCoef_err b (by omega))
  have e : polyFrom (fun k => ((cosA k : ℚ) : ℝ)) (r * r) N 0 = cosSum N r := by
    rw [polyFrom_eq, cosSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zero_add, cosA]; push_cast
    rw [← sq, ← pow_mul]; ring
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have t := cos_sub_cosSum n r
  have t' : |r| ^ (2 * n + 2) / (2 * n + 2).factorial ≤ ((zTrig : ℚ) : ℝ) ^ (n + 1) / (2 * n + 2).factorial := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]
    have : |r| ^ 2 ≤ ((zTrig : ℚ) : ℝ) := by rw [sq, ← abs_mul]; exact hz
    gcongr
  unfold Machine.cosPoly
  set g := b.horner b.cosCoef (b.rnd (r * r)) (n + 1) 0
  rw [e] at h
  calc |g - cos r| = |(g - cosSum (n + 1) r) - (cos r - cosSum (n + 1) r)| := by congr 1; ring
    _ ≤ |g - cosSum (n + 1) r| + |cos r - cosSum (n + 1) r| := abs_sub _ _
    _ ≤ ((hornerBound cosA (fun k => coefErr (2 * k).factorial) zTrig squareErr (n + 1) 0).2 : ℚ)
        + ((zTrig : ℚ) : ℝ) ^ (n + 1) / (2 * n + 2).factorial := add_le_add h (t.trans t')
    _ = _ := by rw [cosPolyErr, show 2 * (n + 1) = 2 * n + 2 by ring]; push_cast; ring

/-- sin r is at least `sinMin·|r|`, cos r at least `cosMin`. -/
theorem le_abs_sin {r : ℝ} (hr : |r| ≤ rTrig) : ((sinMin : ℚ) : ℝ) * |r| ≤ |sin r| := by
  have pos : ∀ r : ℝ, 0 ≤ r → r ≤ rTrig → ((sinMin : ℚ) : ℝ) * r ≤ |sin r| := fun r h₀ h => by
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ (sin_ge_sub_cube h₀)
    have : r ^ 2 ≤ ((zTrig : ℚ) : ℝ) := by rw [zTrig, Rat.cast_pow]; gcongr
    have e : r - r ^ 3 / 6 = (1 - r ^ 2 / 6) * r := by ring
    rw [e, sinMin]; push_cast; gcongr
  rcases abs_cases r with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] at hr ⊢
  · exact pos r h hr
  · have := pos (-r) (by linarith) hr
    rwa [sin_neg, abs_neg] at this

theorem le_cos {r : ℝ} (hr : |r| ≤ rTrig) : ((cosMin : ℚ) : ℝ) ≤ cos r := by
  have h₀ : (0 : ℝ) ≤ rTrig := (abs_nonneg r).trans hr
  have h₁ : cos rTrig ≤ cos |r| := by
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg r) ?_ hr
    rw [rTrig_val]; linarith [pi_gt_three]
  rw [cos_abs] at h₁
  refine le_trans ?_ h₁
  have h := (sum_signs 3).1 rTrig h₀
  have e : cosSum (3 + 1) ((rTrig : ℚ) : ℝ) = ((cosMin : ℚ) : ℝ) := by
    rw [cosMin, zTrig, cosSum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e] at h
  norm_num at h; linarith

/-! ## The reduction -/

/-- A double of at least ½ is a multiple of 2^-53. -/
theorem IsDouble.multiple {x : ℝ} (h : IsDouble x) (hx : 1 / 2 ≤ |x|) : ∃ n : ℤ, x = n * 2 ^ (-53 : ℤ) := by
  obtain ⟨m, e, hm, -, rfl⟩ := h
  have he : -53 ≤ e := by
    by_contra hc
    have h₁ : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₂ : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    have h₃ : (2 : ℝ) ^ (-54 : ℤ) * 2 ^ 53 = 1 / 2 := by norm_num
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)] at hx
    have : |(m : ℝ)| * 2 ^ e < 1 / 2 := by
      calc |(m : ℝ)| * 2 ^ e ≤ |(m : ℝ)| * 2 ^ (-54 : ℤ) := by gcongr
        _ < 2 ^ 53 * 2 ^ (-54 : ℤ) := by gcongr
        _ = 1 / 2 := by rw [mul_comm, h₃]
    linarith
  refine ⟨m * 2 ^ (e + 53).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

/-- **The reduction**: for `|x|` up to 2^20 and a little more, `r` is `x - k·π/2` up to one rounding and `|k|·2^-109`. -/
theorem reduced_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 20 + 1) :
    |b.reduced x| ≤ rTrig ∧ |x - b.quarter x * (π / 2)| ≤ rTrig
      ∧ |b.reduced x - (x - b.quarter x * (π / 2))|
        ≤ 1.0001 * U * |b.reduced x| + 1.2 * 2 ^ (-109 : ℤ) * max 1 |x| + 2 * η := by
  have hη := η_pos
  have hη' := Build.η_le_U
  have hc : ((twoOverPi : ℚ) : ℝ) = 5734161139222659 / 9007199254740992 := by norm_num [twoOverPi]
  have hHi : ((piHalfHi : ℚ) : ℝ) = 7074237752028440 / 4503599627370496 := by norm_num [piHalfHi]
  have hLo : ((piHalfLo : ℚ) : ℝ) = 4967757600021511 / 81129638414606681695789005144064 := by norm_num [piHalfLo]
  have hπ := pi_div_two_near
  rw [Rat.cast_add] at hπ
  have hε : (2 : ℝ) ^ (-109 : ℤ) = 1 / 649037107316853453566312041152512 := by norm_num
  rw [hε] at hπ ⊢
  obtain ⟨π₁, π₂⟩ := abs_le.1 hπ
  rw [rTrig_val]
  unfold Machine.reduced
  -- k against x·2/π
  have t₁ := b.rnd_err (x * (twoOverPi : ℚ))
  have t₂ := b.nint_near (b.rnd (x * (twoOverPi : ℚ)))
  change |_ - ((b.quarter x : ℤ) : ℝ)| ≤ _ at t₂
  set k := b.quarter x with hk
  set t := b.rnd (x * (twoOverPi : ℚ))
  set H := π / 2
  rw [abs_mul, hc, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 9007199254740992)] at t₁
  have k₁ : |(k : ℝ)| ≤ 0.6367 * |x| + 0.5001 := by
    have a₁ : |(k : ℝ)| ≤ |t| + |t - k| := by
      calc |(k : ℝ)| = |t - (t - k)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have a₂ : |t| ≤ |x| * (5734161139222659 / 9007199254740992)
        + |t - x * (5734161139222659 / 9007199254740992)| := by
      calc |t| = |x * (5734161139222659 / 9007199254740992) + (t - x * (5734161139222659 / 9007199254740992))| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 9007199254740992)]
    have := abs_nonneg x
    rw [U_val] at *; linarith
  have kx : |(k : ℝ)| ≤ 1.2 * max 1 |x| := by
    have := le_max_left 1 |x|; have := le_max_right 1 |x|; linarith
  have k₂ : |(k : ℝ)| ≤ 2 ^ 20 := by linarith
  -- the exact rest
  have r₁ : |x - k * H| ≤ 0.7854002 := by
    have one : |1 - 5734161139222659 / 9007199254740992 * H| ≤ 1 / 4503599627370496 := by
      rw [hHi, hLo] at π₁ π₂; rw [abs_le]; constructor <;> linarith
    have e : 5734161139222659 / 9007199254740992 * (x - k * H)
        = -(t - x * (5734161139222659 / 9007199254740992)) + (t - k)
          + k * (1 - 5734161139222659 / 9007199254740992 * H) := by ring
    have a : |5734161139222659 / 9007199254740992 * (x - k * H)| ≤ 0.50000001 := by
      rw [e]
      calc _ ≤ |-(t - x * (5734161139222659 / 9007199254740992))| + |t - k|
            + |k * (1 - 5734161139222659 / 9007199254740992 * H)| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ |t - x * (5734161139222659 / 9007199254740992)| + 1 / 2 + 2 ^ 20 * (1 / 4503599627370496) := by
          rw [abs_neg, abs_mul]; gcongr
        _ ≤ _ := by rw [U_val] at *; linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 9007199254740992)] at a
    linarith
  -- what k times the constants' errors adds
  have kε : |k * (H - (piHalfHi : ℚ) - (piHalfLo : ℚ))|
      ≤ 1.2 * (1 / 649037107316853453566312041152512) * max 1 |x| := by
    rw [abs_mul]
    have : |H - (piHalfHi : ℚ) - (piHalfLo : ℚ)| ≤ 1 / 649037107316853453566312041152512 := by
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1.2 * max 1 |x| * (1 / 649037107316853453566312041152512) := by gcongr
      _ = _ := by ring
  have kε' : |k * (H - (piHalfHi : ℚ) - (piHalfLo : ℚ))| ≤ 1 / 2 ^ 60 := by
    have : max 1 |x| ≤ 2 ^ 20 + 1 := max_le (by norm_num) hx'
    refine kε.trans ?_
    calc _ ≤ 1.2 * (1 / 649037107316853453566312041152512) * ((2 : ℝ) ^ 20 + 1) := by gcongr
      _ ≤ _ := by norm_num
  have kLo : |k * ((piHalfLo : ℚ) : ℝ)| ≤ 1 / 2 ^ 30 := by
    rw [abs_mul, hLo, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 81129638414606681695789005144064)]
    calc _ ≤ (2 : ℝ) ^ 20 * (4967757600021511 / 81129638414606681695789005144064) := by gcongr
      _ ≤ _ := by norm_num
  -- the first fma is exact
  have first : b.rnd (-(k : ℝ) * (piHalfHi : ℚ) + x) = -(k : ℝ) * (piHalfHi : ℚ) + x := by
    by_cases h₀ : k = 0
    · rw [h₀]; simpa using b.rnd_eq hx
    · refine b.rnd_eq ?_
      have k₃ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h₀
      obtain ⟨n, hn⟩ := hx.multiple (by linarith)
      have e : -(k : ℝ) * (piHalfHi : ℚ) + x = ((n - 2 * k * 7074237752028440 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
        rw [hn, hHi]; push_cast; norm_num; ring
      have small : |-(k : ℝ) * (piHalfHi : ℚ) + x| ≤ 1 := by
        have : -(k : ℝ) * (piHalfHi : ℚ) + x
            = (x - k * H) + k * (H - (piHalfHi : ℚ) - (piHalfLo : ℚ)) + k * ((piHalfLo : ℚ) : ℝ) := by ring
        rw [this]
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        linarith
      rw [e] at small ⊢
      refine isDouble_of_le ?_ (by norm_num)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-53 : ℤ)), zpow_neg, ← div_eq_mul_inv,
        div_le_one (by positivity)] at small
      have : ((|n - 2 * k * 7074237752028440| : ℤ) : ℝ) ≤ ((2 ^ 53 : ℤ) : ℝ) := by
        rw [Int.cast_abs]; push_cast at small ⊢; exact_mod_cast small
      exact_mod_cast this
  rw [first]
  -- the second rounds once
  have w₀ : -(k : ℝ) * (piHalfLo : ℚ) + (-(k : ℝ) * (piHalfHi : ℚ) + x)
      = (x - k * H) + k * (H - (piHalfHi : ℚ) - (piHalfLo : ℚ)) := by ring
  rw [w₀]
  set δ := k * (H - (piHalfHi : ℚ) - (piHalfLo : ℚ))
  have w₁ := b.rnd_err ((x - k * H) + δ)
  have w₂ : |(x - k * H) + δ| ≤ |b.rnd ((x - k * H) + δ)| + |b.rnd ((x - k * H) + δ) - ((x - k * H) + δ)| := by
    have := abs_sub_abs_le_abs_sub ((x - k * H) + δ) (b.rnd ((x - k * H) + δ))
    rw [abs_sub_comm] at this; linarith
  have w₃ : |(x - k * H) + δ| ≤ 0.7854002 + 1 / 2 ^ 60 := (abs_add_le _ _).trans (add_le_add r₁ kε')
  set rc := b.rnd ((x - k * H) + δ)
  have w₄ : |rc| ≤ |(x - k * H) + δ| + |rc - ((x - k * H) + δ)| := by
    calc |rc| = |((x - k * H) + δ) + (rc - ((x - k * H) + δ))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  refine ⟨by rw [U_val] at *; linarith, by linarith, ?_⟩
  calc |rc - (x - k * H)| = |(rc - ((x - k * H) + δ)) + δ| := by congr 1; ring
    _ ≤ |rc - ((x - k * H) + δ)| + |δ| := abs_add_le _ _
    _ ≤ _ := by
      have := abs_nonneg rc
      rw [U_val] at *; linarith

/-! ## The kernel -/

/-- sin by quadrants: `n` quarter turns on from `r`. -/
theorem sin_quadrant (r : ℝ) (n : ℤ) : sin (r + n * (π / 2))
    = if 2 ≤ n % 4 then -(if n % 4 % 2 = 1 then cos r else sin r) else (if n % 4 % 2 = 1 then cos r else sin r) := by
  have e : r + n * (π / 2) = r + ((n % 4 : ℤ) : ℝ) * (π / 2) + ((n / 4 : ℤ) : ℝ) * (2 * π) := by
    have : (n : ℝ) = ((n % 4 : ℤ) : ℝ) + 4 * ((n / 4 : ℤ) : ℝ) := by exact_mod_cast (Int.emod_add_mul_ediv n 4).symm
    rw [this]; ring
  rw [e, sin_add_int_mul_two_pi]
  have h₁ := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
  generalize n % 4 = q at *
  interval_cases q
  · simp
  · simp [sin_add_pi_div_two]
  · rw [show r + ((2 : ℤ) : ℝ) * (π / 2) = r + π by norm_num; ring]; simp [sin_add_pi]
  · rw [show r + ((3 : ℤ) : ℝ) * (π / 2) = r + π / 2 + π by push_cast; ring]; simp [sin_add_pi, sin_add_pi_div_two]

/-- The polynomials' errors at the sizes that the tier uses. -/
theorem sinPolyErr_le {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 9) : 0 ≤ sinPolyErr N ∧ sinPolyErr N ≤ 1 / 1024 := by
  interval_cases N <;> decide +kernel
theorem cosPolyErr_le {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 10) : 0 ≤ cosPolyErr N ∧ cosPolyErr N ≤ 1 / 1024 := by
  interval_cases N <;> decide +kernel

/-- One polynomial's value `p` against the function's value `y` at the exact rest: relative to `p`, its error is the
polynomial's over the least value (`X`), the last rounding's, and what the reduction adds. -/
theorem trig_err (b : Build) {NS NC : ℕ} (hS : 3 ≤ NS ∧ NS ≤ 9) (hC : 3 ≤ NC ∧ NC ≤ 10) (shift : ℤ) {x : ℝ}
    (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 20 + 1) {Rel AbsX : ℝ} (hRel : ((trigRel NS NC : ℚ) : ℝ) ≤ 1.001 * Rel)
    (hA : 1.2 * 2 ^ (-109 : ℤ) ≤ AbsX) :
    IsDouble (b.trig NS NC shift x) ∧ |b.trig NS NC shift x - sin (x + shift * (π / 2))|
      ≤ 1.02 * (Rel * |b.trig NS NC shift x| + AbsX * max 1 |x| + 2 ^ (-500 : ℤ)) := by
  obtain ⟨r₁, r₂, r₃⟩ := reduced_err b hx hx'
  have e : x + shift * (π / 2) = (x - b.quarter x * (π / 2)) + ((b.quarter x + shift : ℤ) : ℝ) * (π / 2) := by
    push_cast; ring
  rw [e, sin_quadrant]
  unfold Machine.trig
  dsimp only
  have hη := η_pos
  have hη' := Build.η_le_U
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) :=
    Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have m₀ : (0 : ℝ) < max 1 |x| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hA' : 1.2 * 2 ^ (-109 : ℤ) * max 1 |x| ≤ AbsX * max 1 |x| := by gcongr
  have hZ := zTrig_val
  have hR := rTrig_val
  set r := b.reduced x
  set r' := x - b.quarter x * (π / 2)
  -- the two polynomials
  have sinCase : IsDouble (b.sinPoly NS r) ∧ |b.sinPoly NS r - sin r'|
      ≤ 1.02 * (Rel * |b.sinPoly NS r| + AbsX * max 1 |x| + 2 ^ (-500 : ℤ)) := by
    refine ⟨b.rnd_double _, ?_⟩
    have p₁ := sinPoly_err b (by omega) hS.2 r₁
    have p₂ := le_abs_sin r₁
    obtain ⟨e₀, e₁⟩ := sinPolyErr_le hS.1 hS.2
    have e₀' : (0 : ℝ) ≤ ((sinPolyErr NS : ℚ) : ℝ) := by exact_mod_cast e₀
    have e₁' : ((sinPolyErr NS : ℚ) : ℝ) ≤ 1 / 1024 := by
      have : ((sinPolyErr NS : ℚ) : ℝ) ≤ ((1 / 1024 : ℚ) : ℝ) := Rat.cast_le.2 e₁
      norm_num at this ⊢; exact this
    have hm : ((sinMin : ℚ) : ℝ) = 1 - (102944 / 131072) ^ 2 / 6 := by rw [sinMin]; push_cast; rw [hZ]
    have rel : ((sinPolyErr NS / sinMin + u + u / sinMin : ℚ) : ℝ) ≤ 1.001 * Rel :=
      le_trans (by exact_mod_cast le_max_left _ _) hRel
    push_cast at rel
    rw [u_cast] at rel
    have v₁ := b.rnd_err (r * b.horner b.sinCoef (b.rnd (r * r)) NS 0)
    have s₁ := abs_sin_sub_sin_le r r'
    unfold Machine.sinPoly
    set w := r * b.horner b.sinCoef (b.rnd (r * r)) NS 0
    set v := b.rnd w
    set ep := ((sinPolyErr NS : ℚ) : ℝ)
    set mn := ((sinMin : ℚ) : ℝ)
    have mn₀ : 0 < mn := by rw [hm]; norm_num
    -- X, the polynomial's and the reduction's part of Rel
    set X := (ep + U) / mn with hX
    have hXm : X * mn = ep + U := by rw [hX]; field_simp
    have X₀ : 0 ≤ X := by have := U_pos; positivity
    have X₁ : X ≤ 1 := by rw [hX, div_le_one mn₀, hm, U_val]; linarith
    have rel' : X + U ≤ 1.001 * Rel := by
      have : X + U = ep / mn + U + U / mn := by rw [hX]; ring
      linarith
    have A₀ := abs_nonneg r
    have V₀ := abs_nonneg v
    -- |v| is not much below mn·|r|
    have lower : 0.998 * (mn * |r|) ≤ |v| + η := by
      have a₁ : |sin r| ≤ |w| + |w - sin r| := by
        calc |sin r| = |w - (w - sin r)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have a₂ : |w| ≤ |v| + |v - w| := by
        calc |w| = |v - (v - w)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have a₃ : |r| * ep ≤ |r| * (1 / 1024) := by gcongr
      have a₄ : 0.897 * |r| ≤ mn * |r| := by gcongr; rw [hm]; norm_num
      rw [U_val] at *; linarith
    have main : |r| * (ep + U) ≤ 1.0021 * (|v| + η) * X := by
      calc |r| * (ep + U) = mn * |r| * X := by rw [← hXm]; ring
        _ ≤ 1.0021 * (|v| + η) * X := mul_le_mul_of_nonneg_right (by linarith) X₀
    have wv : |w| ≤ 1.0001 * |v| + 2 * η := by
      have : |w| ≤ |v| + |v - w| := by
        calc |w| = |v - (v - w)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      rw [U_val] at *; linarith
    have hXη : X * η ≤ η := by nlinarith
    have hRV : (X + U) * |v| ≤ 1.001 * Rel * |v| := by gcongr
    have total : |v - sin r'| ≤ |v - w| + |w - sin r| + |sin r - sin r'| := by
      calc |v - sin r'| = |(v - w) + (w - sin r) + (sin r - sin r')| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    have UA : 0 ≤ U * |r| := mul_nonneg U_pos.le A₀
    have UV : 0 ≤ U * |v| := mul_nonneg U_pos.le V₀
    have XV : 0 ≤ X * |v| := mul_nonneg X₀ V₀
    have Uw : U * |w| ≤ 1.0001 * (U * |v|) + η := by rw [U_val] at *; linarith
    have epA : 0 ≤ |r| * ep := by positivity
    have mainA : 1.0001 * (|r| * ep + U * |r|) ≤ 1.0023 * (X * |v|) + 2 * η := by
      have : |r| * (ep + U) = |r| * ep + U * |r| := by ring
      have : 1.0021 * (|v| + η) * X = 1.0021 * (X * |v|) + 1.0021 * (X * η) := by ring
      linarith
    have hRV' : X * |v| + U * |v| ≤ 1.001 * (Rel * |v|) := by linarith
    linarith
  have cosCase : IsDouble (b.cosPoly NC r) ∧ |b.cosPoly NC r - cos r'|
      ≤ 1.02 * (Rel * |b.cosPoly NC r| + AbsX * max 1 |x| + 2 ^ (-500 : ℤ)) := by
    constructor
    · unfold Machine.cosPoly
      obtain ⟨n, rfl⟩ : ∃ n, NC = n + 2 := ⟨NC - 2, by omega⟩
      rw [Machine.horner]; exact b.rnd_double _
    have p₁ := cosPoly_err b (by omega) hC.2 r₁
    have p₂ := le_cos r₁
    obtain ⟨e₀, e₁⟩ := cosPolyErr_le hC.1 hC.2
    have e₀' : (0 : ℝ) ≤ ((cosPolyErr NC : ℚ) : ℝ) := by exact_mod_cast e₀
    have e₁' : ((cosPolyErr NC : ℚ) : ℝ) ≤ 1 / 1024 := by
      have : ((cosPolyErr NC : ℚ) : ℝ) ≤ ((1 / 1024 : ℚ) : ℝ) := Rat.cast_le.2 e₁
      norm_num at this ⊢; exact this
    have hm : ((cosMin : ℚ) : ℝ) = 1 - (102944 / 131072) ^ 2 / 2 + ((102944 / 131072) ^ 2) ^ 2 / 24
        - ((102944 / 131072) ^ 2) ^ 3 / 720 := by rw [cosMin]; push_cast; rw [hZ]
    have rel : ((cosPolyErr NC / cosMin + u * zTrig / cosMin : ℚ) : ℝ) ≤ 1.001 * Rel :=
      le_trans (by exact_mod_cast le_max_right _ _) hRel
    push_cast at rel
    rw [u_cast, hZ] at rel
    -- cos moves by at most the mean argument times the argument's error
    have s₁ : |cos r - cos r'| ≤ 102944 / 131072 * |r - r'| := by
      rw [cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
      have a₁ := abs_sin_le_abs (x := (r + r') / 2)
      have a₂ := abs_sin_le_abs (x := (r - r') / 2)
      have a₃ : |(r + r') / 2| ≤ 102944 / 131072 := by
        rw [abs_div, abs_two, div_le_iff₀ (by norm_num)]
        exact (abs_add_le _ _).trans (by linarith)
      have a₄ : |(r - r') / 2| = |r - r'| / 2 := by rw [abs_div, abs_two]
      calc 2 * |sin ((r + r') / 2)| * |sin ((r - r') / 2)| ≤ 2 * (102944 / 131072) * (|r - r'| / 2) := by
            rw [← a₄]; gcongr; exact a₁.trans a₃
        _ = _ := by ring
    set v := b.cosPoly NC r
    set ep := ((cosPolyErr NC : ℚ) : ℝ)
    set mn := ((cosMin : ℚ) : ℝ)
    have mn₀ : 0.707 < mn := by rw [hm]; norm_num
    have mn₁ : 0 < mn := by linarith
    set X := (ep + U * (102944 / 131072) ^ 2) / mn with hX
    have hXm : X * mn = ep + U * (102944 / 131072) ^ 2 := by rw [hX]; field_simp
    have X₀ : 0 ≤ X := by have := U_pos; positivity
    have rel' : X ≤ 1.001 * Rel := by
      have : X = ep / mn + U * (102944 / 131072) ^ 2 / mn := by rw [hX]; ring
      linarith
    have lower : 0.998 * mn ≤ |v| := by
      have : |cos r| ≤ |v| + |v - cos r| := by
        calc |cos r| = |v - (v - cos r)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have := le_abs_self (cos r)
      linarith
    have main : ep + U * (102944 / 131072) ^ 2 ≤ 1.0021 * (|v| * X) := by
      calc _ = mn * X := by rw [← hXm]; ring
        _ ≤ 1.0021 * |v| * X := mul_le_mul_of_nonneg_right (by linarith) X₀
        _ = _ := by ring
    have hRV : |v| * X ≤ 1.001 * (Rel * |v|) := by
      calc |v| * X ≤ |v| * (1.001 * Rel) := by gcongr
        _ = _ := by ring
    have total : |v - cos r'| ≤ |v - cos r| + |cos r - cos r'| := by
      calc |v - cos r'| = |(v - cos r) + (cos r - cos r')| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have Ur : U * |r| ≤ U * (102944 / 131072) := by have := U_pos; gcongr; rw [← hR]; exact r₁
    have part : 102944 / 131072 * |r - r'| ≤ 1.0001 * (U * (102944 / 131072) ^ 2)
        + (1.2 * 2 ^ (-109 : ℤ) * max 1 |x| + 2 * η) := by
      have pos : 0 ≤ 1.2 * (2 : ℝ) ^ (-109 : ℤ) * max 1 |x| := by positivity
      linarith
    have XV : 0 ≤ |v| * X := by positivity
    linarith
  -- the quadrant and the sign
  split_ifs with h₁ h₂ h₂
  · refine ⟨cosCase.1.neg, ?_⟩; rw [abs_neg, ← neg_sub', abs_neg]; exact cosCase.2
  · refine ⟨sinCase.1.neg, ?_⟩; rw [abs_neg, ← neg_sub', abs_neg]; exact sinCase.2
  · exact cosCase
  · exact sinCase

/-! ## What `fp_decide` gets -/

/-- `input_double` of index `j` on the notch `p/q`, where the value need not be a double. -/
def Machine.inputDouble {α : Type} [Field α] (b : Machine α) (p q : ℕ) (j : ℤ) : α :=
  b.rnd (b.rnd ((j : α) * b.rnd p) / b.rnd q)

/-- It is within `input_rel` of the exact value. -/
theorem inputDouble_err (b : Build) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hq' : q < 2 ^ 64) (j : ℤ) :
    |b.inputDouble p q j - j * p / q| ≤ 1 / 2 ^ 50 * |b.inputDouble p q j| := by
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 66 := by
    have : (1 : ℝ) / 2 ^ 66 = 2 ^ (-66 : ℤ) := by norm_num
    rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have small : (1 : ℝ) / 2 ^ 66 ≤ 1 / 2 := by norm_num
  have hU := U_val
  have pos : ∀ j : ℤ, 0 < j → |b.inputDouble p q j - j * p / q| ≤ 1 / 2 ^ 50 * |b.inputDouble p q j| := fun j hj => by
    have j₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have p₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have q₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have q₂ : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq'.le
    obtain ⟨a₁, a₂⟩ := b.rnd_between (x := p) (by linarith)
    obtain ⟨c₁, c₂⟩ := b.rnd_between (x := q) (by linarith)
    have a₀ : 1 / 2 ≤ b.rnd p := by rw [hU] at a₁; linarith
    have c₀ : 1 / 2 ≤ b.rnd q := by rw [hU] at c₁; linarith
    have m₀ : 1 / 2 ≤ j * b.rnd p := by nlinarith
    obtain ⟨m₁, m₂⟩ := b.rnd_between (x := j * b.rnd p) (by linarith)
    have hjp : (1 : ℝ) ≤ j * p := by nlinarith
    -- the product and the divisor against the exact ones
    have m₃ : j * p * (1 - 2 * U) ≤ b.rnd (j * b.rnd p) := by
      calc j * p * (1 - 2 * U) ≤ j * (p * (1 - U)) * (1 - U) := by rw [hU]; linarith
        _ ≤ j * b.rnd p * (1 - U) := by gcongr; rw [hU]; norm_num
        _ ≤ _ := m₁
    have m₄ : b.rnd (j * b.rnd p) ≤ j * p * (1 + 2.001 * U) := by
      calc _ ≤ j * b.rnd p * (1 + U) := m₂
        _ ≤ j * (p * (1 + U)) * (1 + U) := by gcongr
        _ ≤ _ := by rw [hU]; linarith
    have q₀ : (0 : ℝ) < q := by linarith
    have r₀ : 0 < b.rnd q := by linarith
    set y : ℝ := j * p / q with hy
    have yq : y * q = j * p := by rw [hy]; field_simp
    have y₀ : 1 / 2 ^ 64 ≤ y := by
      rw [hy, div_le_div_iff₀ (by positivity) q₀]; nlinarith
    have d₁ : y * (1 - 3.001 * U) ≤ b.rnd (j * b.rnd p) / b.rnd q := by
      rw [le_div_iff₀ r₀]
      calc y * (1 - 3.001 * U) * b.rnd q ≤ y * (1 - 3.001 * U) * (q * (1 + U)) := by
            gcongr; exact mul_nonneg (by linarith [(by positivity : (0 : ℝ) < 1 / 2 ^ 64)]) (by rw [hU]; norm_num)
        _ = y * q * ((1 - 3.001 * U) * (1 + U)) := by ring
        _ ≤ y * q * (1 - 2 * U) := by rw [yq]; gcongr; rw [hU]; norm_num
        _ ≤ _ := by rw [yq]; exact m₃
    have d₂ : b.rnd (j * b.rnd p) / b.rnd q ≤ y * (1 + 3.002 * U) := by
      rw [div_le_iff₀ r₀]
      calc _ ≤ j * p * (1 + 2.001 * U) := m₄
        _ ≤ y * q * ((1 + 3.002 * U) * (1 - U)) := by rw [yq]; gcongr; rw [hU]; norm_num
        _ = y * (1 + 3.002 * U) * (q * (1 - U)) := by ring
        _ ≤ _ := by gcongr
    have d₀ : (2 : ℝ) ^ (-1022 : ℤ) ≤ b.rnd (j * b.rnd p) / b.rnd q := by
      refine tiny.trans (le_trans ?_ d₁)
      rw [hU]; norm_num at y₀ ⊢; linarith
    obtain ⟨e₁, e₂⟩ := b.rnd_between d₀
    unfold Machine.inputDouble
    generalize b.rnd (j * b.rnd p) / b.rnd q = d at *
    have x₀ : 0 < b.rnd d := by
      have : 0 < d := lt_of_lt_of_le (by positivity) d₀
      rw [hU] at e₁; linarith
    have y₁ : 0 < y := lt_of_lt_of_le (by positivity) y₀
    rw [abs_of_pos x₀, abs_le]
    rw [hU] at *
    norm_num at *
    constructor <;> linarith
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have h := pos (-j) (by omega)
    have e : b.inputDouble p q (-j) = -b.inputDouble p q j := by
      unfold Machine.inputDouble
      push_cast
      rw [neg_mul, b.rnd_neg, neg_div, b.rnd_neg]
    rw [e, abs_neg] at h
    rw [← abs_neg]
    convert h using 2
    push_cast; ring
  · simp [Machine.inputDouble, b.rnd_eq isDouble_zero]
  · exact pos j hj

/-- The code's bound, as it is rounded, against its formula. -/
theorem trigBound_ge (b : Build) {Rel AbsX v x : ℝ} (hR : 0 ≤ Rel) (hA : 0 ≤ AbsX) :
    2 ^ (-500 : ℤ) ≤ b.trigBound Rel AbsX v x
      ∧ 0.99 * (Rel * |v| + AbsX * max 1 |x| + 2 ^ (-500 : ℤ)) ≤ b.trigBound Rel AbsX v x := by
  have hη := η_pos
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) :=
    Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have m₀ : (0 : ℝ) ≤ max 1 |x| := le_trans zero_le_one (le_max_left _ _)
  have h₁ : 0 ≤ Rel * |v| := by positivity
  have h₂ : 0 ≤ AbsX * max 1 |x| := by positivity
  have nn : ∀ n (y z : ℝ), 0 ≤ y * z → 0 ≤ b.prod n y z := fun n y z h => by
    unfold Machine.prod; split_ifs
    · exact h
    · exact b.rnd_nonneg h
  have p₁ := (abs_le.1 (b.prod_err 10 Rel |v|)).1
  have p₂ := (abs_le.1 (b.prod_err 11 AbsX (max 1 |x|))).1
  have p₃ := nn 10 _ _ h₁
  have p₄ := nn 11 _ _ h₂
  unfold Machine.trigBound
  rw [e]
  rw [abs_of_nonneg h₁] at p₁
  rw [abs_of_nonneg h₂] at p₂
  generalize b.prod 10 Rel |v| = P at *
  generalize b.prod 11 AbsX (max 1 |x|) = P' at *
  have s₀ := b.rnd_nonneg (add_nonneg p₃ p₄)
  have s₁ := (abs_le.1 (b.rnd_err (P + P'))).1
  rw [abs_of_nonneg (add_nonneg p₃ p₄)] at s₁
  generalize b.rnd (P + P') = S at *
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · have s₂ := (abs_le.1 (b.rnd_err (S + 2 ^ (-500 : ℤ)))).1
    rw [abs_of_nonneg (by linarith)] at s₂
    rw [U_val] at *
    linarith

/-- **The kernels of sin and cos keep their bounds**: the value and bound of `fp_attempt` at the double `x'` read for the
input `x`. `cos` is `sin` a quarter turn on (`shift` 1).
`Rel` and `AbsX` are the code's constants; `Check.lean` compares them with `trigRel`. -/
theorem trig_bound (b : Build) {NS NC : ℕ} (hS : 3 ≤ NS ∧ NS ≤ 9) (hC : 3 ≤ NC ∧ NC ≤ 10)
    (shift : ℤ) {x x' : ℝ} (hx : IsDouble x') (hx' : |x'| ≤ 2 ^ 20 + 1) {Rel AbsX : ℝ}
    (hRel : ((trigRel NS NC : ℚ) : ℝ) ≤ 1.001 * Rel) (hA : 1.2 * 2 ^ (-109 : ℤ) ≤ AbsX) {bound : ℝ}
    (hb : (x' = x ∧ bound = b.trigBound Rel AbsX (b.trig NS NC shift x') x')
      ∨ (|x' - x| ≤ 1 / 2 ^ 50 * |x'| ∧ bound = b.inputBound (b.trigBound Rel AbsX (b.trig NS NC shift x') x') x')) :
    IsDouble (b.trig NS NC shift x') ∧ 2 ^ (-500 : ℤ) ≤ bound ∧ U * |b.trig NS NC shift x'| ≤ bound
      ∧ |b.trig NS NC shift x' - sin (x + shift * (π / 2))| ≤ 1.1 * bound ∧ 2 ^ (-109 : ℤ) ≤ bound := by
  obtain ⟨d, e⟩ := trig_err b hS hC shift hx hx' hRel hA
  have relU : 1.99 * U ≤ Rel := by
    have h₁ : (2 * u : ℚ) ≤ trigRel NS NC := by
      refine le_trans ?_ (le_max_left _ _)
      have h₂ := (sinPolyErr_le hS.1 hS.2).1
      have h₃ : (0 : ℚ) < sinMin ∧ sinMin ≤ 1 := by constructor <;> decide +kernel
      have h₄ : (0 : ℚ) < u := by unfold u; norm_num
      have h₅ : u ≤ u / sinMin := by rw [le_div_iff₀ h₃.1]; nlinarith
      have h₆ : 0 ≤ sinPolyErr NS / sinMin := div_nonneg h₂ h₃.1.le
      linarith
    have h₂ : ((2 * u : ℚ) : ℝ) ≤ ((trigRel NS NC : ℚ) : ℝ) := by exact_mod_cast h₁
    rw [Rat.cast_mul, u_cast] at h₂
    have := U_pos
    push_cast at h₂
    linarith
  have R₀ : 0 ≤ Rel := le_trans (by have := U_pos; positivity) relU
  have A₀ : 0 ≤ AbsX := le_trans (by positivity) hA
  obtain ⟨t₁, t₂⟩ := trigBound_ge b (v := b.trig NS NC shift x') (x := x') R₀ A₀
  set v := b.trig NS NC shift x'
  have td : IsDouble (b.trigBound Rel AbsX v x') := b.rnd_double _
  set B := b.trigBound Rel AbsX v x'
  have m₀ : (0 : ℝ) ≤ max 1 |x'| := le_trans zero_le_one (le_max_left _ _)
  have Am : 0 ≤ AbsX * max 1 |x'| := by positivity
  have Uv : 1.99 * (U * |v|) ≤ Rel * |v| := by
    calc _ = 1.99 * U * |v| := by ring
      _ ≤ _ := by gcongr
  have p₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have UV₀ : 0 ≤ U * |v| := mul_nonneg U_pos.le (abs_nonneg v)
  -- AbsX alone keeps the bound from getting small
  have floor : 1.2 * 2 ^ (-109 : ℤ) ≤ AbsX * max 1 |x'| := by
    calc _ ≤ AbsX * 1 := by rw [mul_one]; exact hA
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have RV₀ : 0 ≤ Rel * |v| := by positivity
  have B₁ : 2 ^ (-109 : ℤ) ≤ B := by
    have q : (0 : ℝ) < 2 ^ (-109 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-109 : ℤ) = t at *
    generalize (2 : ℝ) ^ (-500 : ℤ) = t' at *
    linarith
  refine ⟨d, ?_⟩
  rcases hb with ⟨rfl, rfl⟩ | ⟨hi, rfl⟩
  · exact ⟨t₁, by linarith, by linarith, B₁⟩
  · -- the input's rounding moves sin by no more than itself, and the code adds that much
    have lip : |v - sin (x + shift * (π / 2))|
        ≤ |v - sin (x' + shift * (π / 2))| + 1 / 2 ^ 50 * |x'| := by
      have h := abs_sin_sub_sin_le (x' + shift * (π / 2)) (x + shift * (π / 2))
      rw [add_sub_add_right_eq_sub] at h
      calc _ = |(v - sin (x' + shift * (π / 2))) + (sin (x' + shift * (π / 2)) - sin (x + shift * (π / 2)))| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have X₀ : 0 ≤ 1 / 2 ^ 50 * |x'| := by positivity
    have q₁ := (abs_le.1 (b.prod_err 12 (1 / 2 ^ 50) |x'|)).1
    rw [abs_of_nonneg X₀] at q₁
    have q₀ : 0 ≤ b.prod 12 (1 / 2 ^ 50) |x'| := by
      unfold Machine.prod; split_ifs
      · exact X₀
      · exact b.rnd_nonneg X₀
    have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) :=
      Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have hη := η_pos
    unfold Machine.inputBound
    generalize b.prod 12 (1 / 2 ^ 50) |x'| = Q at *
    have ge : B ≤ b.rnd (B + Q) := by
      calc B = b.rnd B := (b.rnd_eq td).symm
        _ ≤ _ := b.rnd_mono (by linarith)
    have s := (abs_le.1 (b.rnd_err (B + Q))).1
    rw [abs_of_nonneg (by linarith)] at s
    refine ⟨t₁.trans ge, by linarith, ?_, B₁.trans ge⟩
    generalize 1 / 2 ^ 50 * |x'| = X at *
    rw [U_val] at *
    linarith

end Libq
