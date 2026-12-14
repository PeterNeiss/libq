module

public import Libq.Fits
public import Libq.Horner

/-!
# A certificate for polynomials on an interval

`nonnegOn` cuts an interval in halves until, about each middle, the constant term outweighs the rest. It runs in the
kernel on exact rationals, so a fit's error bound is checked again here, not taken from Sollya.
-/

@[expose] public section

namespace Libq

/-- A polynomial from its coefficients, the constant term first. -/
def evalP : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * evalP p x

def addP : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

theorem evalP_addP (p q : List ℚ) (x : ℝ) : evalP (addP p q) x = evalP p x + evalP q x := by
  induction p generalizing q with
  | nil => simp [addP, evalP]
  | cons a p ih =>
    cases q with
    | nil => simp [addP, evalP]
    | cons b q => simp only [addP, evalP, ih]; push_cast; ring

def scaleP (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

theorem evalP_scaleP (c : ℚ) (p : List ℚ) (x : ℝ) : evalP (scaleP c p) x = c * evalP p x := by
  induction p with
  | nil => simp [scaleP, evalP]
  | cons a p ih => simp only [scaleP, List.map_cons, evalP] at ih ⊢; rw [ih]; push_cast; ring

/-- `p (x + c)`. -/
def shiftP (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => let q := shiftP c p; addP [a] (addP (0 :: q) (scaleP c q))

theorem evalP_shiftP (c : ℚ) (p : List ℚ) (x : ℝ) : evalP (shiftP c p) x = evalP p (x + c) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [shiftP, evalP_addP, evalP, evalP_scaleP, ih]; push_cast; ring

/-- A bound of `|p x|` for `|x| ≤ h`. -/
def spread (h : ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: p => |a| + h * spread h p

theorem abs_evalP_le {h : ℚ} {x : ℝ} (hx : |x| ≤ h) (p : List ℚ) : |evalP p x| ≤ (spread h p : ℚ) := by
  induction p with
  | nil => simp [evalP, spread]
  | cons a p ih =>
    simp only [evalP, spread]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : (0 : ℝ) ≤ h := (abs_nonneg x).trans hx
    gcongr

/-- Whether the constant term outweighs the rest for `|x| ≤ h`. -/
def outweighs (h : ℚ) : List ℚ → Bool
  | [] => true
  | a :: p => h * spread h p ≤ a

def nonnegOn (p : List ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, lo, hi => outweighs ((hi - lo) / 2) (shiftP ((lo + hi) / 2) p)
  | n + 1, lo, hi => outweighs ((hi - lo) / 2) (shiftP ((lo + hi) / 2) p)
      || (nonnegOn p n lo ((lo + hi) / 2) && nonnegOn p n ((lo + hi) / 2) hi)

theorem nonneg_of_outweighs {p : List ℚ} {lo hi : ℚ} (h : outweighs ((hi - lo) / 2) (shiftP ((lo + hi) / 2) p) = true)
    {x : ℝ} (h₁ : (lo : ℝ) ≤ x) (h₂ : x ≤ hi) : 0 ≤ evalP p x := by
  have e : evalP p x = evalP (shiftP ((lo + hi) / 2) p) (x - ((lo + hi) / 2 : ℚ)) := by rw [evalP_shiftP]; congr 1; ring
  rw [e]
  have hx : |x - ((lo + hi) / 2 : ℚ)| ≤ (((hi - lo) / 2 : ℚ) : ℝ) := by
    push_cast; rw [abs_le]; constructor <;> linarith
  generalize shiftP ((lo + hi) / 2) p = q at *
  cases q with
  | nil => simp [evalP]
  | cons a q =>
    simp only [outweighs, decide_eq_true_eq] at h
    have h' : (((hi - lo) / 2 * spread ((hi - lo) / 2) q : ℚ) : ℝ) ≤ a := by exact_mod_cast h
    have s := abs_evalP_le hx q
    generalize x - ((lo + hi) / 2 : ℚ) = y at *
    have : |y * evalP q y| ≤ ((hi - lo) / 2 * spread ((hi - lo) / 2) q : ℚ) := by
      rw [abs_mul, Rat.cast_mul]
      exact mul_le_mul hx s (abs_nonneg _) ((abs_nonneg y).trans hx)
    simp only [evalP]
    linarith [(abs_le.1 this).1]

theorem nonnegOn_sound {p : List ℚ} {n : ℕ} {lo hi : ℚ} (h : nonnegOn p n lo hi = true) {x : ℝ} (h₁ : (lo : ℝ) ≤ x)
    (h₂ : x ≤ hi) : 0 ≤ evalP p x := by
  induction n generalizing lo hi with
  | zero => exact nonneg_of_outweighs h h₁ h₂
  | succ n ih =>
    simp only [nonnegOn, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨a, b⟩
    · exact nonneg_of_outweighs h h₁ h₂
    · rcases le_total x (((lo + hi) / 2 : ℚ) : ℝ) with hm | hm
      · exact ih a h₁ hm
      · exact ih b hm h₂

/-- The rational `m / 2^k` of a fit. -/
def dyadic (c : ℤ × ℕ) : ℚ := c.1 / 2 ^ c.2
def Fit.poly (f : Fit) : List ℚ := f.coef.map dyadic
/-- Coefficient `k`, as Horner's rule takes it. -/
def Fit.at (f : Fit) (k : ℕ) : ℚ := f.poly.getD k 0

/-- Every coefficient is a double. -/
def Fit.doubles (f : Fit) : Bool := f.coef.all fun c => |c.1| < 2 ^ 53 && c.2 ≤ 1074

theorem Fit.at_double {f : Fit} (h : f.doubles = true) (k : ℕ) : IsDouble (f.at k : ℚ) := by
  unfold Fit.at Fit.poly
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hc : f.coef[k]? with
  | none => simpa using isDouble_zero
  | some c =>
    have := List.all_eq_true.1 h c (List.mem_of_getElem? hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨c.1, -(c.2 : ℤ), this.1, by omega, ?_⟩
    simp only [Option.map_some, Option.getD_some, dyadic]
    push_cast; rw [zpow_neg, zpow_natCast]; rfl

/-- Horner's exact polynomial is the list's. -/
theorem polyFrom_getD (p : List ℚ) (x : ℝ) (j : ℕ) :
    polyFrom (fun k => ((p.getD k 0 : ℚ) : ℝ)) x (p.length - j) j = evalP (p.drop j) x := by
  generalize hn : p.length - j = n
  induction n generalizing j with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    have hj : j < p.length := by omega
    rw [polyFrom, ih (j + 1) (by omega), List.drop_eq_getElem_cons hj, evalP]
    simp [List.getD_eq_getElem?_getD, hj]; ring

end Libq
