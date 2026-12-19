module

public import Libq.ExpKernel
public import Libq.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The series of arcsin

arcsin x = Σ c_k·x^(2k+1), c_k = C(2k, k)/(4^k·(2k + 1)): a partial sum of M terms is within 1.155·x^(2M+1)/(2M + 1)
below arcsin x for 0 ≤ x ≤ 1/2. Its derivative is the partial sum P of the binomial series of 1/√(1 − z), z = x², and
1 − (1 − z)·P(z)² is a polynomial with z^M as a factor, bounded in the kernel (`binFacts M`); so 1/√(1 − z) − P(z) lies in
[0, 1.155·z^M].

The kernel checks the signs of polynomials over the integers (`nonnegQ`): with rational coefficients every step would
reduce a fraction, three times slower.
-/

@[expose] public section

namespace Libq
open Real Finset

/-! ## Signs of polynomials, in integers -/

/-- A polynomial with integer coefficients, the constant term first. -/
def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * evalZ p x

def addZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addZ p q

theorem evalZ_addZ (p q : List ℤ) (x : ℝ) : evalZ (addZ p q) x = evalZ p x + evalZ q x := by
  induction p generalizing q with
  | nil => simp [addZ, evalZ]
  | cons a p ih =>
    cases q with
    | nil => simp [addZ, evalZ]
    | cons b q => simp only [addZ, evalZ, ih]; push_cast; ring

theorem evalZ_map (c : ℤ) (p : List ℤ) (x : ℝ) : evalZ (p.map (c * ·)) x = c * evalZ p x := by
  induction p with
  | nil => simp [evalZ]
  | cons a p ih => simp only [List.map_cons, evalZ, ih]; push_cast; ring

/-- `p (x + c)`. -/
def shiftZ (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => let q := shiftZ c p; addZ [a] (addZ (0 :: q) (q.map (c * ·)))

theorem evalZ_shiftZ (c : ℤ) (p : List ℤ) (x : ℝ) : evalZ (shiftZ c p) x = evalZ p (x + c) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [shiftZ, evalZ_addZ, evalZ, evalZ_map, ih]; push_cast; ring

/-- Coefficient `i` times `w^(n − 1 − i)`, n the length: `w^(n−1)·p(X/w)`. -/
def weigh (w : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (a * w ^ p.length) :: weigh w p

theorem evalZ_weigh {w : ℤ} (hw : (w : ℝ) ≠ 0) (p : List ℤ) (X : ℝ) :
    evalZ (weigh w p) X * w = (w : ℝ) ^ p.length * evalZ p (X / w) := by
  induction p with
  | nil => simp [weigh, evalZ]
  | cons a p ih =>
    simp only [weigh, evalZ, List.length_cons]
    push_cast
    have : (↑a * ↑w ^ p.length + X * evalZ (weigh w p) X) * ↑w = ↑a * ↑w ^ p.length * w + X * (evalZ (weigh w p) X * w) := by
      ring
    rw [this, ih]
    field_simp
    ring

/-- A bound of `|p y|` for `|y| ≤ h`. -/
def spreadZ (h : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => |a| + h * spreadZ h p

theorem abs_evalZ_le {h : ℤ} {y : ℝ} (hy : |y| ≤ h) (p : List ℤ) : |evalZ p y| ≤ (spreadZ h p : ℝ) := by
  induction p with
  | nil => simp [evalZ, spreadZ]
  | cons a p ih =>
    simp only [evalZ, spreadZ]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : (0 : ℝ) ≤ h := (abs_nonneg y).trans hy
    gcongr

/-- Whether the constant term outweighs the rest for `|y| ≤ h`. -/
def outweighsZ (h : ℤ) : List ℤ → Bool
  | [] => true
  | a :: p => h * spreadZ h p ≤ a

theorem nonneg_of_outweighsZ {h : ℤ} {p : List ℤ} (hp : outweighsZ h p = true) {y : ℝ} (hy : |y| ≤ h) :
    0 ≤ evalZ p y := by
  cases p with
  | nil => simp [evalZ]
  | cons a q =>
    simp only [outweighsZ, decide_eq_true_eq] at hp
    have h' : ((h * spreadZ h q : ℤ) : ℝ) ≤ a := by exact_mod_cast hp
    have s := abs_evalZ_le hy q
    have : |y * evalZ q y| ≤ ((h * spreadZ h q : ℤ) : ℝ) := by
      rw [abs_mul, Int.cast_mul]
      exact mul_le_mul hy s (abs_nonneg _) ((abs_nonneg y).trans hy)
    simp only [evalZ]
    linarith [(abs_le.1 this).1]

/-- Whether p ≥ 0 on [a/2^s, b/2^s]: around the middle (a + b)/2^(s+1) in units of 2^-(s+1), or on both halves. -/
def nonnegOnZ (p : List ℤ) : ℕ → ℤ → ℤ → ℕ → Bool
  | 0, a, b, s => outweighsZ (b - a) (shiftZ (a + b) (weigh (2 ^ (s + 1)) p))
  | n + 1, a, b, s => outweighsZ (b - a) (shiftZ (a + b) (weigh (2 ^ (s + 1)) p))
      || (nonnegOnZ p n (2 * a) (a + b) (s + 1) && nonnegOnZ p n (a + b) (2 * b) (s + 1))

theorem nonneg_of_outweighsZ' {p : List ℤ} {a b : ℤ} {s : ℕ}
    (h : outweighsZ (b - a) (shiftZ (a + b) (weigh (2 ^ (s + 1)) p)) = true) {x : ℝ} (h₁ : (a : ℝ) / 2 ^ s ≤ x)
    (h₂ : x ≤ (b : ℝ) / 2 ^ s) : 0 ≤ evalZ p x := by
  have w₀ : (0 : ℝ) < 2 ^ (s + 1) := by positivity
  have ww : (((2 : ℤ) ^ (s + 1) : ℤ) : ℝ) = 2 ^ (s + 1) := by push_cast; rfl
  have hX : |x * 2 ^ (s + 1) - ((a + b : ℤ) : ℝ)| ≤ ((b - a : ℤ) : ℝ) := by
    have e : (2 : ℝ) ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
    have s₀ : (0 : ℝ) < 2 ^ s := by positivity
    rw [div_le_iff₀ s₀] at h₁; rw [le_div_iff₀ s₀] at h₂
    push_cast; rw [abs_le, e]; constructor <;> nlinarith
  have n := nonneg_of_outweighsZ h hX
  rw [evalZ_shiftZ, sub_add_cancel] at n
  have e := evalZ_weigh (w := 2 ^ (s + 1)) (by rw [ww]; positivity) p (x * 2 ^ (s + 1))
  rw [ww, mul_div_cancel_right₀ x w₀.ne'] at e
  by_contra hc
  push Not at hc
  have : ((2 : ℝ) ^ (s + 1)) ^ p.length * evalZ p x < 0 := mul_neg_of_pos_of_neg (by positivity) hc
  have : 0 ≤ evalZ (weigh (2 ^ (s + 1)) p) (x * 2 ^ (s + 1)) * 2 ^ (s + 1) := by positivity
  linarith

theorem nonnegOnZ_sound {p : List ℤ} {n : ℕ} {a b : ℤ} {s : ℕ} (h : nonnegOnZ p n a b s = true) {x : ℝ}
    (h₁ : (a : ℝ) / 2 ^ s ≤ x) (h₂ : x ≤ (b : ℝ) / 2 ^ s) : 0 ≤ evalZ p x := by
  induction n generalizing a b s with
  | zero => exact nonneg_of_outweighsZ' h h₁ h₂
  | succ n ih =>
    simp only [nonnegOnZ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨l, r⟩
    · exact nonneg_of_outweighsZ' h h₁ h₂
    · have e₁ : ((2 * a : ℤ) : ℝ) / 2 ^ (s + 1) = (a : ℝ) / 2 ^ s := by push_cast; rw [pow_succ]; field_simp
      have e₂ : ((2 * b : ℤ) : ℝ) / 2 ^ (s + 1) = (b : ℝ) / 2 ^ s := by push_cast; rw [pow_succ]; field_simp
      rcases le_total x (((a + b : ℤ) : ℝ) / 2 ^ (s + 1)) with hm | hm
      · exact ih l (by rwa [e₁]) hm
      · exact ih r hm (by rwa [e₂])

/-- The least common denominator of rational coefficients. -/
def denLcm (p : List ℚ) : ℕ := p.foldl (fun a c => Nat.lcm a c.den) 1

/-- Whether p ≥ 0 on [a/2^s, b/2^s], checked on its multiple with integer coefficients. -/
def nonnegQ (p : List ℚ) (n : ℕ) (a b : ℤ) (s : ℕ) : Bool :=
  let D := denLcm p
  0 < D && p.all (fun c => (c * (D : ℚ)).den = 1) && nonnegOnZ (p.map fun c => (c * (D : ℚ)).num) n a b s

theorem nonnegQ_sound {p : List ℚ} {n : ℕ} {a b : ℤ} {s : ℕ} (h : nonnegQ p n a b s = true) {x : ℝ}
    (h₁ : (a : ℝ) / 2 ^ s ≤ x) (h₂ : x ≤ (b : ℝ) / 2 ^ s) : 0 ≤ evalP p x := by
  simp only [nonnegQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨D₀, hd⟩, hz⟩ := h
  have z := nonnegOnZ_sound hz h₁ h₂
  set D := denLcm p
  have e : ∀ q : List ℚ, (∀ c ∈ q, (c * (D : ℚ)).den = 1) →
      evalZ (q.map fun c => (c * (D : ℚ)).num) x = D * evalP q x := fun q hq => by
    induction q with
    | nil => simp [evalZ, evalP]
    | cons c q ih =>
      simp only [List.map_cons, evalZ, evalP]
      rw [ih fun c' h' => hq c' (List.mem_cons_of_mem _ h')]
      have : (((c * (D : ℚ)).num : ℤ) : ℝ) = ((c * (D : ℚ) : ℚ) : ℝ) := by
        rw [← Rat.intCast_num_of_den_eq_one (hq c (List.mem_cons_self ..))]; push_cast; rfl
      rw [this]; push_cast; ring
  rw [e p hd] at z
  have : (0 : ℝ) < D := by exact_mod_cast D₀
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg this hc
  linarith

/-! ## The coefficients -/

/-- The series of arcsin(x)/x in x², and that of 1/√(1 − z): C(2k, k)/4^k. -/
def asinCoef (k : ℕ) : ℚ := ((2 * k).choose k : ℚ) / 4 ^ k / (2 * k + 1)
def binCoef (k : ℕ) : ℚ := ((2 * k).choose k : ℚ) / 4 ^ k
def asinTaylor (M : ℕ) : List ℚ := (List.range M).map asinCoef
def binSeries (M : ℕ) : List ℚ := (List.range M).map binCoef

/-- The product of two polynomials. -/
def mulP : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => addP (scaleP a q) (0 :: mulP p q)

theorem evalP_mulP (p q : List ℚ) (x : ℝ) : evalP (mulP p q) x = evalP p x * evalP q x := by
  induction p with
  | nil => simp [mulP, evalP]
  | cons a p ih => simp only [mulP, evalP_addP, evalP_scaleP, evalP, ih]; ring

theorem evalP_split (p : List ℚ) (M : ℕ) (x : ℝ) : evalP p x = evalP (p.take M) x + x ^ M * evalP (p.drop M) x := by
  induction p generalizing M with
  | nil => simp [evalP]
  | cons a p ih =>
    cases M with
    | zero => simp [evalP]
    | succ M => simp only [List.take_succ_cons, List.drop_succ_cons, evalP, ih M]; ring

theorem evalP_zeros {p : List ℚ} (h : p.all (· = 0) = true) (x : ℝ) : evalP p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [evalP, h.1, ih h.2]

/-- 1 − (1 − z)·P(z)²: what the binomial partial sum leaves. -/
def binRest (M : ℕ) : List ℚ := addP [1] (scaleP (-1) (mulP [1, -1] (mulP (binSeries M) (binSeries M))))

/-- The first `M` coefficients of the rest are 0, and the rest over z^M lies in [0, 1] up to 1/4. -/
def binFacts (M : ℕ) : Bool :=
  ((binRest M).take M).all (· = 0) && nonnegQ ((binRest M).drop M) 8 0 1 2
    && nonnegQ (addP [1] (scaleP (-1) ((binRest M).drop M))) 8 0 1 2

theorem binCoef_nonneg (k : ℕ) : 0 ≤ binCoef k := by unfold binCoef; positivity

theorem binSeries_eval (M : ℕ) (z : ℝ) : evalP (binSeries M) z = ∑ k ∈ range M, (binCoef k : ℝ) * z ^ k := by
  rw [binSeries, evalP_map_range]; exact sum_congr rfl fun k _ => by ring

theorem quarter {z : ℝ} (z₀ : 0 ≤ z) (z₁ : z ≤ 1 / 4) : ((0 : ℤ) : ℝ) / 2 ^ 2 ≤ z ∧ z ≤ ((1 : ℤ) : ℝ) / 2 ^ 2 := by
  norm_num; exact ⟨z₀, z₁⟩

/-- **1/√(1 − z) against the binomial partial sum**, 0 ≤ z ≤ 1/4. -/
theorem bin_sub {M : ℕ} (hM : binFacts M = true) (z : ℝ) (z₀ : 0 ≤ z) (z₁ : z ≤ 1 / 4) :
    0 ≤ 1 / √(1 - z) - evalP (binSeries M) z ∧ 1 / √(1 - z) - evalP (binSeries M) z ≤ 1.155 * z ^ M := by
  simp only [binFacts, Bool.and_eq_true] at hM
  obtain ⟨⟨f₁, f₂⟩, f₃⟩ := hM
  obtain ⟨q₁, q₂⟩ := quarter z₀ z₁
  have r₀ := nonnegQ_sound f₂ q₁ q₂
  have r₁ := nonnegQ_sound f₃ q₁ q₂
  simp only [evalP_addP, evalP_scaleP, evalP] at r₁
  push_cast at r₁
  have e := evalP_split (binRest M) M z
  rw [evalP_zeros f₁, zero_add] at e
  have eb : evalP (binRest M) z = 1 - (1 - z) * evalP (binSeries M) z ^ 2 := by
    simp only [binRest, evalP_addP, evalP_scaleP, evalP_mulP, evalP]; push_cast; ring
  have P₀ : 0 ≤ evalP (binSeries M) z := by
    rw [binSeries_eval]; exact sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast binCoef_nonneg k) (by positivity)
  set R := evalP ((binRest M).drop M) z
  set P := evalP (binSeries M) z
  set F := √(1 - z)
  have F₀ : 0.866 ≤ F := le_sqrt_of_sq_le (by linarith)
  have FF : F ^ 2 = 1 - z := sq_sqrt (by linarith)
  have zM : 0 ≤ z ^ M := by positivity
  -- (1 − FP)(1 + FP) = z^M·R
  have key : (1 - F * P) * (1 + F * P) = z ^ M * R := by
    have : (1 - F * P) * (1 + F * P) = 1 - F ^ 2 * P ^ 2 := by ring
    rw [this, FF, ← e, eb]
  have FP : 0 ≤ F * P := by positivity
  have d₀ : 0 ≤ 1 - F * P := by
    by_contra h; push Not at h
    have : (1 - F * P) * (1 + F * P) < 0 := mul_neg_of_neg_of_pos h (by linarith)
    have : 0 ≤ z ^ M * R := mul_nonneg zM r₀
    linarith
  have d₁ : 1 - F * P ≤ z ^ M := by
    have h₁ : z ^ M * R ≤ z ^ M * 1 := mul_le_mul_of_nonneg_left (by linarith) zM
    have h₂ : (1 - F * P) * 1 ≤ (1 - F * P) * (1 + F * P) := mul_le_mul_of_nonneg_left (by linarith) d₀
    linarith
  have ex : 1 / F - P = (1 - F * P) / F := by field_simp
  rw [ex]
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

/-! ## The partial sums -/

/-- The first `M` terms of arcsin's series. -/
noncomputable def asinSum (M : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range M, (asinCoef k : ℝ) * x ^ (2 * k + 1)

theorem asinSum_eval (M : ℕ) (x : ℝ) : asinSum M x = x * evalP (asinTaylor M) (x ^ 2) := by
  rw [asinTaylor, evalP_map_range, asinSum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← pow_mul]; ring

theorem asinSum_deriv (M : ℕ) (x : ℝ) : HasDerivAt (asinSum M) (evalP (binSeries M) (x ^ 2)) x := by
  rw [binSeries_eval]
  unfold asinSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (hasDerivAt_pow (2 * k + 1) x).const_mul ((asinCoef k : ℚ) : ℝ)
  convert h using 1
  have : ((binCoef k : ℚ) : ℝ) = (asinCoef k : ℝ) * (2 * k + 1) := by
    unfold binCoef asinCoef; push_cast; field_simp
  rw [this, ← pow_mul]; push_cast; ring

theorem asinSum_zero (M : ℕ) : asinSum M 0 = 0 := by simp [asinSum]

/-- A function with a nonnegative derivative inside [0, c], continuous on it and 0 at 0, is nonnegative there. -/
theorem nonneg_of_deriv_Icc {f f' : ℝ → ℝ} {c : ℝ} (h₀ : f 0 = 0) (hc : ContinuousOn f (Set.Icc 0 c))
    (h : ∀ x ∈ Set.Ioo 0 c, HasDerivAt f (f' x) x) (h' : ∀ x ∈ Set.Ioo 0 c, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ c) : 0 ≤ f x := by
  have c₀ : 0 ≤ c := hx.trans hx'
  have mono : MonotoneOn f (Set.Icc 0 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hc (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Icc] at hy; exact (h y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hy; rw [(h y hy).deriv]; exact h' y hy
  rw [← h₀]; exact mono ⟨le_rfl, c₀⟩ ⟨hx, hx'⟩ hx

/-- **arcsin against its partial sum**, 0 ≤ x ≤ 1/2. -/
theorem arcsin_sub_asinSum {M : ℕ} (hM : binFacts M = true) {x : ℝ} (x₀ : 0 ≤ x) (x₁ : x ≤ 1 / 2) :
    0 ≤ arcsin x - asinSum M x ∧ arcsin x - asinSum M x ≤ 1.155 * x ^ (2 * M + 1) / (2 * M + 1) := by
  have der : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun y => arcsin y - asinSum M y)
      (1 / √(1 - y ^ 2) - evalP (binSeries M) (y ^ 2)) y := fun y hy =>
    (hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])).sub (asinSum_deriv M y)
  have cont : ContinuousOn (fun y => arcsin y - asinSum M y) (Set.Icc 0 (1 / 2)) := by
    unfold asinSum; fun_prop
  have b : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ 1 / √(1 - y ^ 2) - evalP (binSeries M) (y ^ 2)
      ∧ 1 / √(1 - y ^ 2) - evalP (binSeries M) (y ^ 2) ≤ 1.155 * (y ^ 2) ^ M := fun y hy =>
    bin_sub hM (y ^ 2) (sq_nonneg y) (by nlinarith [hy.1, hy.2])
  constructor
  · exact nonneg_of_deriv_Icc (f := fun y => arcsin y - asinSum M y) (by simp [asinSum_zero]) cont der
      (fun y hy => (b y hy).1) x₀ x₁
  · have d₂ : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt
        (fun y => 1.155 * y ^ (2 * M + 1) / (2 * M + 1) - (arcsin y - asinSum M y))
        (1.155 * (y ^ 2) ^ M - (1 / √(1 - y ^ 2) - evalP (binSeries M) (y ^ 2))) y := fun y hy => by
      have h := (((hasDerivAt_pow (2 * M + 1) y).const_mul (1.155 : ℝ)).div_const (2 * (M : ℝ) + 1)).sub (der y hy)
      convert h using 1
      have : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
      rw [← pow_mul]; push_cast; field_simp
    have := nonneg_of_deriv_Icc (f := fun y => 1.155 * y ^ (2 * M + 1) / (2 * M + 1) - (arcsin y - asinSum M y))
      (by simp [asinSum_zero]) (by unfold asinSum; fun_prop) d₂ (fun y hy => by linarith [(b y hy).2]) x₀ x₁
    linarith

/-- x ≤ arcsin x for 0 ≤ x ≤ 1. -/
theorem le_arcsin_self {x : ℝ} (x₀ : 0 ≤ x) (x₁ : x ≤ 1) : x ≤ arcsin x := by
  have := sin_le (arcsin_nonneg.2 x₀)
  rwa [sin_arcsin (by linarith) x₁] at this

end Libq
