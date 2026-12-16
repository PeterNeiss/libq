module

public import Libq.RootCore
public import Libq.Poly

/-!
# The series of ∛(1 + u)

The eight terms that the double-double ∛ takes (`lean_cbrt_c`, include/q/math/detail/dd.hpp): their cube is 1 + u up to u⁹,
which bounds what the sum leaves out.
-/

@[expose] public section

namespace Libq
open Real

/-! ## Polynomials by their coefficients' sizes -/

/-- `Σ |p_i|·Z^i`, and the same of the derivative. -/
def absP : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: p, Z => |a| + Z * absP p Z
def absDP : List ℚ → ℚ → ℚ
  | [], _ => 0
  | _ :: p, Z => absP p Z + Z * absDP p Z

theorem absP_nonneg (p : List ℚ) {Z : ℚ} (hZ : 0 ≤ Z) : 0 ≤ absP p Z := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => unfold absP; positivity

theorem absDP_nonneg (p : List ℚ) {Z : ℚ} (hZ : 0 ≤ Z) : 0 ≤ absDP p Z := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => unfold absDP; have := absP_nonneg p hZ; positivity

theorem evalP_abs (p : List ℚ) {Z : ℚ} {x : ℝ} (hx : |x| ≤ Z) : |evalP p x| ≤ (absP p Z : ℚ) := by
  have hZ : (0 : ℝ) ≤ Z := (abs_nonneg x).trans hx
  induction p with
  | nil => simp [evalP, absP]
  | cons a p ih =>
    unfold evalP absP
    push_cast
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; gcongr

theorem evalP_move (p : List ℚ) {Z : ℚ} {x y : ℝ} (hx : |x| ≤ Z) (hy : |y| ≤ Z) :
    |evalP p x - evalP p y| ≤ |x - y| * (absDP p Z : ℚ) := by
  have hZ : (0 : ℝ) ≤ Z := (abs_nonneg x).trans hx
  induction p with
  | nil => simp [evalP, absDP]
  | cons a p ih =>
    unfold evalP absDP
    push_cast
    have e : a + x * evalP p x - (a + y * evalP p y) = (x - y) * evalP p y + x * (evalP p x - evalP p y) := by ring
    rw [e]
    calc _ ≤ |x - y| * |evalP p y| + |x| * |evalP p x - evalP p y| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |x - y| * (absP p Z : ℚ) + Z * (|x - y| * (absDP p Z : ℚ)) := by gcongr; exact evalP_abs p hy
      _ = _ := by ring

/-! ## The series -/

/-- `Q` with ∛(1 + u) = 1 + u/3 + u²·Q(u) + …. -/
def cbrtQ : List ℚ := [-1 / 9, 5 / 81, -10 / 243, 22 / 729, -154 / 6561, 374 / 19683, -935 / 59049]
/-- What the cube of the eight terms has past 1 + u, over u⁹. -/
def cbrtRest : List ℚ :=
  [-21505 / 531441, 4301 / 531441, -1564 / 531441, 13685 / 14348907, 0, -21505 / 43046721, 894608 / 1162261467,
    -1062347 / 1162261467, 3437005 / 3486784401, -132262075 / 282429536481, 71203055 / 282429536481, -38700398 / 282429536481,
    548523734 / 7625597484987, -88471570 / 2541865828329, 326960150 / 22876792454961, -817400375 / 205891132094649]

set_option maxHeartbeats 1000000 in
theorem cbrtQ_cube (u : ℝ) : (1 + u / 3 + u ^ 2 * evalP cbrtQ u) ^ 3 = 1 + u + u ^ 9 * evalP cbrtRest u := by
  simp only [cbrtQ, cbrtRest, evalP]
  push_cast
  ring

/-- The reduced argument's range: half a step over the table's point, and the point's rounding. -/
def cbrtR : ℚ := 416 / 100000

theorem cbrtQ_facts : absP cbrtQ cbrtR ≤ 1114 / 10000 ∧ absDP cbrtQ cbrtR ≤ 621 / 10000 ∧ absP cbrtRest cbrtR ≤ 406 / 10000 := by
  decide +kernel

theorem cbrtR_val : ((cbrtR : ℚ) : ℝ) = 416 / 100000 := by norm_num [cbrtR]

theorem cbrtQ_abs {u : ℝ} (hu : |u| ≤ 416 / 100000) : |evalP cbrtQ u| ≤ 1114 / 10000 := by
  have h := evalP_abs cbrtQ (Z := cbrtR) (by rw [cbrtR_val]; exact hu)
  have : ((absP cbrtQ cbrtR : ℚ) : ℝ) ≤ ((1114 / 10000 : ℚ) : ℝ) := by exact_mod_cast cbrtQ_facts.1
  push_cast at this; exact h.trans this

theorem cbrtQ_move {u v : ℝ} (hu : |u| ≤ 416 / 100000) (hv : |v| ≤ 416 / 100000) :
    |evalP cbrtQ u - evalP cbrtQ v| ≤ |u - v| * (621 / 10000) := by
  have h := evalP_move cbrtQ (Z := cbrtR) (by rw [cbrtR_val]; exact hu) (by rw [cbrtR_val]; exact hv)
  have : ((absDP cbrtQ cbrtR : ℚ) : ℝ) ≤ ((621 / 10000 : ℚ) : ℝ) := by exact_mod_cast cbrtQ_facts.2.1
  push_cast at this; exact h.trans (by gcongr)

/-- **∛(1 + u) against the eight terms**, for |u| ≤ 0.00416. -/
theorem cbrt_series {u : ℝ} (hu : |u| ≤ 416 / 100000) : |1 + u / 3 + u ^ 2 * evalP cbrtQ u - cbrt (1 + u)| ≤ 6 / 10 ^ 24 := by
  obtain ⟨u₁, u₂⟩ := abs_le.1 hu
  have q := abs_le.1 (cbrtQ_abs hu)
  have R := evalP_abs cbrtRest (Z := cbrtR) (by rw [cbrtR_val]; exact hu)
  have R' : ((absP cbrtRest cbrtR : ℚ) : ℝ) ≤ ((406 / 10000 : ℚ) : ℝ) := by exact_mod_cast cbrtQ_facts.2.2
  have c := cbrtQ_cube u
  have t := cbrt_cube (1 + u)
  have u2 : u ^ 2 ≤ (416 / 100000) ^ 2 := by rw [← sq_abs]; gcongr
  have u2' := sq_nonneg u
  set P := 1 + u / 3 + u ^ 2 * evalP cbrtQ u with hP
  set g := cbrt (1 + u)
  have P₁ : 0.99 ≤ P := by rw [hP]; nlinarith [q.1]
  have g₁ : 0.99 ≤ g := cube_le (by rw [t]; norm_num; linarith)
  have e : (P - g) * (P ^ 2 + P * g + g ^ 2) = u ^ 9 * evalP cbrtRest u := by
    have : (P - g) * (P ^ 2 + P * g + g ^ 2) = P ^ 3 - g ^ 3 := by ring
    rw [this, c, t]; ring
  have s : 2.9 ≤ P ^ 2 + P * g + g ^ 2 := by nlinarith
  have b : |u ^ 9 * evalP cbrtRest u| ≤ (416 / 100000) ^ 9 * (406 / 10000) := by
    rw [abs_mul, abs_pow]; push_cast at R'; gcongr; exact R.trans R'
  rw [← e, abs_mul, abs_of_pos (by linarith : 0 < P ^ 2 + P * g + g ^ 2)] at b
  have : |P - g| * 2.9 ≤ (416 / 100000) ^ 9 * (406 / 10000) := le_trans (by gcongr) b
  norm_num at this ⊢; linarith

end Libq
