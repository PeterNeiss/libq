module

public import Libq.LogHL
public import Libq.ExpLike

/-!
# pow on the double tier

`pow_k` (include/q/math/detail/fp.hpp): b^e = e^(e·ln b), the product as a double or, for fine outputs, as a pair; and
Base^x from ln Base as a constant pair. In every build the value lies within its bound.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

/-- `exp_k::value` of a pair. -/
def expValueLo (N : ℕ) (x lo : α) : α :=
  b.rnd (b.horner (fun k => (((expFit N).at k : ℚ) : α)) (b.rnd (b.expRest x + lo)) N 0 * 2 ^ b.expQuotient x)

/-- The exponent e·l for a logarithm `l` as a pair: the rounded product, and what it leaves out. -/
def pairExponent (n : ℕ) (l : DD α) (e : α) : α × α :=
  let y := b.rnd (e * l.hi)
  (y, b.rnd (b.rnd (e * l.hi - y) + b.prod n e l.lo))

/-- `pow_k::pow`'s exponent e·ln x and its low part: from the log as a double, or for fine outputs as a pair. -/
def powExponent (fine : Bool) (M : ℕ) (x e : α) : α × α :=
  if fine then b.pairExponent 52 (b.logHL x) e else (b.rnd (e * b.logValue M x), 0)

def powValue (fine : Bool) (N M : ℕ) (x e : α) : α :=
  let y := b.powExponent fine M x e
  if fine then b.expValueLo N y.1 y.2 else b.expValue N y.1

/-- Its bound `v·(ERel + |y|·YRel) + tiny`, and what `fp_attempt_pow` adds for the inputs' roundings. -/
def powBound (ERel YRel v y : α) : α := b.rnd (b.prod 54 v (b.rnd (ERel + b.prod 53 |y| YRel)) + 1 / 2 ^ 500)
def powInputs (rb re bound v y e : α) : α :=
  b.rnd (bound + b.prod 57 v (b.rnd (b.prod 55 rb |e| + b.prod 56 re |y|)))
end Machine

/-! ## exp of a pair -/

/-- `exp_k::RelLo`, before `up`. -/
def expRelLo (N : ℕ) : ℚ := expRel N + u * rExp

theorem expRelLo_facts {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) : expRelLo N ≤ 1 / 5000 := by
  interval_cases N <;> decide +kernel

theorem expValueLo_err (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {x lo : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 746)
    (hl : |lo| ≤ 1 / 10 ^ 6) :
    |b.expValueLo N x lo - exp (x + lo)| ≤ 1.16 * ((expRelLo N : ℚ) : ℝ) * b.expValueLo N x lo + 4 * η
      ∧ 0 ≤ b.expValueLo N x lo ∧ exp (x + lo) ≤ 1.001 * b.expValueLo N x lo + 4 * η := by
  obtain ⟨r₁, -, r₃⟩ := expRest_err b hx hx'
  have hη := Build.η_le_U
  have hη₀ := η_pos
  have rel : ((expRelLo N : ℚ) : ℝ) = expPolyRel N + ((2 * (u * rExp) + 1100 / 2 ^ 86 : ℚ) : ℝ) := by
    rw [expRelLo, expRel, expPolyRel]; push_cast; ring
  have dl : ((2 * (u * rExp) + 1100 / 2 ^ 86 : ℚ) : ℝ) ≤ 1 / 1000 := by
    have : (2 * (u * rExp) + 1100 / 2 ^ 86 : ℚ) ≤ 1 / 1000 := by decide +kernel
    have : ((2 * (u * rExp) + 1100 / 2 ^ 86 : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have R₁ : ((expRelLo N : ℚ) : ℝ) ≤ 0.0002 := by
    have : ((expRelLo N : ℚ) : ℝ) ≤ ((1 / 5000 : ℚ) : ℝ) := by exact_mod_cast expRelLo_facts h₁ h₂
    push_cast at this; linarith
  rw [rel] at R₁ ⊢
  have e₁ := b.rnd_err (b.expRest x + lo)
  have e₂ := abs_add_le (b.expRest x) lo
  unfold Machine.expValueLo
  set r := b.rnd (b.expRest x + lo)
  refine expPoly_err b h₁ h₂ (r := r) (ρ := x + lo - b.expQuotient x * log 2) ?_ ?_ dl R₁
    (by rw [← exp_int_mul_log_two, ← exp_add]; congr 1; ring)
  · have : |r| ≤ |b.expRest x + lo| + |r - (b.expRest x + lo)| := by
      calc |r| = |(b.expRest x + lo) + (r - (b.expRest x + lo))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [rExp_val]; rw [U_val] at *; norm_num at *; linarith
  · calc _ = |(r - (b.expRest x + lo)) + (b.expRest x - (x - b.expQuotient x * log 2))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        have : ((2 * (u * rExp) + 1100 / 2 ^ 86 : ℚ) : ℝ) = U * rExp + ((u * rExp + 1100 / 2 ^ 86 : ℚ) : ℝ) := by
          push_cast; rw [u_cast]; ring
        rw [this]
        refine add_le_add ?_ r₃
        rw [rExp_val]; rw [U_val] at *; norm_num at *; linarith

/-! ## The exponent -/

/-- The exponent from a logarithm as a pair, which lies within `r` of L relatively. -/
theorem pairExponent_err (b : Build) (n : ℕ) {l : DD ℝ} (o : l.Ok) {L R e : ℝ} (R₀ : 0 ≤ R) (R₁ : R ≤ 15 / 100 * U)
    (l' : |l.val - L| ≤ R * |L| + 60 * η) :
    |(b.pairExponent n l e).2| ≤ 4 * (U * |(b.pairExponent n l e).1|) + 10 * η
      ∧ |(b.pairExponent n l e).1 + (b.pairExponent n l e).2 - e * L|
        ≤ (1.0013 * R + 4.2 * U ^ 2) * |(b.pairExponent n l e).1| + η * (20 + 80 * |e|) := by
  have hU := U_val
  have hη := η_pos
  have ηU := Build.η_le_U
  have E₀ := abs_nonneg e
  have ηE : 0 ≤ η * |e| := by positivity
  unfold Machine.pairExponent
  dsimp only
  change |l.hi + l.lo - L| ≤ _ at l'
  have lo₁ := o.small
  set h := l.hi
  set lo := l.lo
  have s := b.rnd_err (e * h)
  set y := b.rnd (e * h)
  have δ := b.rnd_err (e * h - y)
  set d := b.rnd (e * h - y)
  have p := b.prod_err n e lo
  set P := b.prod n e lo
  have f := b.rnd_err (d + P)
  set ylo := b.rnd (d + P)
  have y₀ := abs_nonneg y
  have eh : |e * h| ≤ 1.001 * |y| + 2 * η := by
    have : |e * h| ≤ |y| + |y - e * h| := by
      calc |e * h| = |y - (y - e * h)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [hU] at s; linarith
  have elo : |e * lo| ≤ U * |e * h| := by
    rw [abs_mul, abs_mul]
    calc |e| * |lo| ≤ |e| * (U * |h|) := by gcongr
      _ = _ := by ring
  rw [abs_sub_comm] at s
  have d₁ : |d| ≤ |e * h - y| + |d - (e * h - y)| := by
    calc |d| = |(e * h - y) + (d - (e * h - y))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have P₁ : |P| ≤ |e * lo| + |P - e * lo| := by
    calc |P| = |e * lo + (P - e * lo)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have dP := abs_add_le d P
  have ylo₁ : |ylo| ≤ |d + P| + |ylo - (d + P)| := by
    calc |ylo| = |(d + P) + (ylo - (d + P))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  refine ⟨by rw [hU] at *; linarith, ?_⟩
  have L₁ : |L| ≤ 1.0001 * |h| + 61 * η := by
    have a : |L| ≤ |h| + |lo| + |h + lo - L| := by
      calc |L| = |h + lo - (h + lo - L)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have : R * |L| ≤ 0.00001 * |L| := by gcongr; rw [hU] at R₁; linarith
    have := abs_nonneg h
    rw [hU] at lo₁; linarith
  have g : |e * (h + lo - L)| ≤ 1.0002 * (R * |e * h|) + 61 * (η * |e|) := by
    rw [abs_mul, abs_mul e h]
    calc _ ≤ |e| * (R * (1.0001 * |h| + 61 * η) + 60 * η) := by
          gcongr; exact l'.trans (by gcongr)
      _ = 1.0001 * (R * (|e| * |h|)) + (61 * R + 60) * (η * |e|) := by ring
      _ ≤ _ := by
        have : 0 ≤ R * (|e| * |h|) := by positivity
        have : (61 * R + 60) * (η * |e|) ≤ 61 * (η * |e|) := by gcongr; rw [hU] at R₁; linarith
        linarith
  have Rh : R * |e * h| ≤ R * (1.001 * |y| + 2 * η) := by gcongr
  have Rη : R * η ≤ 1 * η := by gcongr; rw [hU] at R₁; linarith
  have Ry : 0 ≤ R * |y| := by positivity
  calc |y + ylo - e * L| = |(ylo - (d + P)) + (d - (e * h - y)) + (P - e * lo) + e * (h + lo - L)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by rw [hU] at *; linarith

/-- `pow_k::YRel`, before `up`, of the two forms. -/
def powYRel (fine : Bool) (M : ℕ) : ℚ := if fine then hlRel + 8 * u ^ 2 else logRel M + 2 * u

theorem powExponent_err (b : Build) (fine : Bool) {M : ℕ} (h₁ : 2 ≤ M) (h₂ : M ≤ 9) {x e : ℝ} (hx : IsDouble x) (x₀ : 0 < x)
    (hL : |log x| ≤ 300000) :
    |(b.powExponent fine M x e).2| ≤ 4 * (U * |(b.powExponent fine M x e).1|) + 10 * η
      ∧ |(b.powExponent fine M x e).1 + (b.powExponent fine M x e).2 - e * log x|
        ≤ 1.18 * ((powYRel fine M : ℚ) : ℝ) * |(b.powExponent fine M x e).1| + η * (20 + 80 * |e|) := by
  have hU := U_val
  have hη := η_pos
  have ηU := Build.η_le_U
  have E₀ := abs_nonneg e
  have ηE : 0 ≤ η * |e| := by positivity
  cases fine
  · -- the log as a double
    have l := logValue_err b h₁ h₂ hx x₀
    have R₁ : ((logRel M : ℚ) : ℝ) ≤ ((1 / 5000 : ℚ) : ℝ) := by exact_mod_cast (logRel_facts h₁ h₂).2.2
    have R₀ : (0 : ℝ) ≤ ((logRel M : ℚ) : ℝ) := by
      have a := (logRel_facts h₁ h₂).1
      have c : (0 : ℚ) < dyadic (atanhFit M).err := (atanhFit_facts h₁ h₂).2.1
      have : (0 : ℚ) ≤ logRel M := by
        have z : (0 : ℚ) ≤ 2 * u / (1 - zLog) := by decide +kernel
        have u₀ : (0 : ℚ) < u := by unfold u; norm_num
        unfold logRel; positivity
      exact_mod_cast this
    have Y : ((powYRel false M : ℚ) : ℝ) = ((logRel M : ℚ) : ℝ) + 2 * U := by
      unfold powYRel; rw [ite_eq_right (by simp)]; push_cast; rw [u_cast]
    unfold Machine.powExponent
    rw [ite_eq_right (by simp), Y]
    dsimp only
    push_cast at R₁
    set w := b.logValue M x
    have s := b.rnd_err (e * w)
    set y := b.rnd (e * w)
    have y₀ := abs_nonneg y
    refine ⟨by rw [abs_zero]; have := U_pos; positivity, ?_⟩
    have ew : |e * w| ≤ 1.001 * |y| + 2 * η := by
      have : |e * w| ≤ |y| + |y - e * w| := by
        calc |e * w| = |y - (y - e * w)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      rw [hU] at s; linarith
    have d : |e * (w - log x)| ≤ 1.17 * (((logRel M : ℚ) : ℝ) * |e * w|) + 5 * (η * |e|) := by
      rw [abs_mul, abs_mul e w]
      calc _ ≤ |e| * (1.17 * ((logRel M : ℚ) : ℝ) * |w| + 5 * η) := by gcongr
        _ = _ := by ring
    have R₂ : ((logRel M : ℚ) : ℝ) * |e * w| ≤ ((logRel M : ℚ) : ℝ) * (1.001 * |y| + 2 * η) := by gcongr
    have R₃ : ((logRel M : ℚ) : ℝ) * η ≤ 1 / 5000 * η := by gcongr
    have R₄ : 0 ≤ ((logRel M : ℚ) : ℝ) * |y| := by positivity
    calc |y + 0 - e * log x| = |(y - e * w) + e * (w - log x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  · -- and as a pair
    obtain ⟨o, l⟩ := logHL_err b x₀ hx hL
    have R₁ : ((hlRel : ℚ) : ℝ) ≤ ((14 / 100 * u : ℚ) : ℝ) := by exact_mod_cast splitRel_facts.2.2.1
    have R₀ : ((0 : ℚ) : ℝ) ≤ ((hlRel : ℚ) : ℝ) := by
      have h := splitRel_facts
      have : (0 : ℚ) ≤ 10 / 100 * u := by unfold u; norm_num
      exact_mod_cast this.trans (h.2.1.trans h.1)
    have Y : ((powYRel true M : ℚ) : ℝ) = ((hlRel : ℚ) : ℝ) + 8 * U ^ 2 := by
      unfold powYRel; rw [ite_eq_left rfl]; push_cast; rw [u_cast]
    push_cast at R₁ R₀
    rw [u_cast] at R₁
    have U₀ := U_pos
    obtain ⟨h₁, h₂⟩ := pairExponent_err b 52 (e := e) o (by positivity) (by linarith) l
    unfold Machine.powExponent
    rw [ite_eq_left rfl, Y]
    refine ⟨h₁, h₂.trans ?_⟩
    gcongr; linarith [sq_nonneg U]

/-! ## The inputs' roundings -/

/-- ln moves by a rounding of its argument as much as that is relatively. -/
theorem log_round {x x' r : ℝ} (hx : 0 < x) (hx' : 0 < x') (h : |x' - x| ≤ r * x') (hr : r ≤ 1 / 1000) :
    |log x' - log x| ≤ 1.0011 * r := by
  have d : |x / x' - 1| ≤ r := by
    rw [div_sub_one hx'.ne', abs_div, abs_of_pos hx', div_le_iff₀ hx', abs_sub_comm]; exact h
  have m := abs_log_le (δ := x / x' - 1) (d.trans hr)
  rw [add_sub_cancel, log_div hx.ne' hx'.ne'] at m
  rw [abs_sub_comm]
  exact m.trans (by gcongr)

/-- The exponent e·ln x at the doubles that the tier reads against the exact one. -/
theorem powInput_move {x x' e e' rb re : ℝ} (hx : 0 < x) (hx' : 0 < x') (hb : |x' - x| ≤ rb * x') (he : |e' - e| ≤ re * |e'|)
    (b₀ : 0 ≤ rb) (b₁ : rb ≤ 1 / 2 ^ 50) (r₀ : 0 ≤ re) (r₁ : re ≤ 1 / 2 ^ 50) :
    |e' * log x' - e * log x| ≤ 1.0012 * (rb * |e'|) + re * |e' * log x'| := by
  have m := log_round hx hx' hb (b₁.trans (by norm_num))
  have E₀ := abs_nonneg e'
  have R : 0 ≤ rb * |e'| := by positivity
  have l : |log x| ≤ |log x'| + 1.0011 * rb := by
    calc |log x| = |log x' - (log x' - log x)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  calc |e' * log x' - e * log x| = |e' * (log x' - log x) + (e' - e) * log x| := by congr 1; ring
    _ ≤ |e'| * |log x' - log x| + |e' - e| * |log x| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |e'| * (1.0011 * rb) + re * |e'| * (|log x'| + 1.0011 * rb) := by gcongr
    _ = 1.0011 * (rb * |e'|) + re * |e' * log x'| + re * (1.0011 * (rb * |e'|)) := by rw [abs_mul]; ring
    _ ≤ _ := by
      have : re * (1.0011 * (rb * |e'|)) ≤ 1 / 2 ^ 50 * (1.0011 * (rb * |e'|)) := by gcongr
      linarith

/-! ## The kernel -/

theorem tiny_η' : 1000000000 * η ≤ 2 ^ (-500 : ℤ) := by
  calc 1000000000 * η = 1000 * η * 1000000 := by ring
    _ ≤ 2 ^ (-564 : ℤ) * 2 ^ (64 : ℤ) := by gcongr; exacts [Build.η_le, by norm_num]
    _ = _ := by rw [← zpow_add₀ (by norm_num)]; norm_num

theorem exp_sub_one_le_500 {d : ℝ} (hd : |d| ≤ 1 / 500) : |exp d - 1| ≤ 1.002 * |d| := by
  have h := abs_exp_sub_one_sub_id_le (x := d) (by linarith)
  have : d ^ 2 ≤ 0.002 * |d| := by rw [← sq_abs]; nlinarith [abs_nonneg d]
  calc |exp d - 1| = |(exp d - 1 - d) + d| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- A value near e^Y against e^T. -/
theorem exp_total {v Y T R X : ℝ} (v₀ : 0 ≤ v) (h₁ : |v - exp Y| ≤ 1.162 * (R * v) + 4 * η) (h₂ : exp Y ≤ 1.001 * v + 4 * η)
    (hX : |Y - T| ≤ X) (X₁ : X ≤ 1 / 500) : |v - exp T| ≤ 1.162 * (R * v) + 1.0031 * (X * v) + 5 * η := by
  have X₀ := (abs_nonneg _).trans hX
  have hη := η_pos
  have m := exp_sub_one_le_500 (d := T - Y) (by rw [abs_sub_comm]; exact hX.trans X₁)
  have e : exp Y - exp T = -(exp Y * (exp (T - Y) - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
  have a : |exp Y - exp T| ≤ (1.001 * v + 4 * η) * (1.002 * X) := by
    rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
    gcongr; exact m.trans (by gcongr; rw [abs_sub_comm]; exact hX)
  have Xv : 0 ≤ X * v := by positivity
  have Xη : X * η ≤ 1 / 500 * η := by gcongr
  calc |v - exp T| = |(v - exp Y) + (exp Y - exp T)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The bound from below. -/
theorem powBound_ge (b : Build) {R Q v y : ℝ} (hR : 1.4 * U ≤ R) (hQ : 0 ≤ Q) (hv : 0 ≤ v) :
    2 ^ (-500 : ℤ) ≤ b.powBound R Q v y ∧ 0.999 * (R * v + Q * |y| * v) + 900 * η ≤ b.powBound R Q v y := by
  have hη := η_pos
  have hU := U_val
  have ηU := Build.η_le_U
  have tiny := tiny_η
  have y₀ := abs_nonneg y
  have R₀ : 0 ≤ R := le_trans (by have := U_pos; positivity) hR
  have Qy : 0 ≤ Q * |y| := by positivity
  have a₁ := prod_ge b 53 y₀ hQ
  have p₀ : 0 ≤ R + b.prod 53 |y| Q := by
    unfold Machine.prod; split_ifs
    · positivity
    · exact add_nonneg R₀ (b.rnd_nonneg (by positivity))
  have a₂ := rnd_ge b p₀
  have r₀ := b.rnd_nonneg p₀
  set K := b.rnd (R + b.prod 53 |y| Q)
  have a₃ := prod_ge b 54 hv r₀
  have q₀ : 0 ≤ b.prod 54 v K := by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have K₁ : 0.9999 * (R + Q * |y|) ≤ K := by rw [hU] at hR a₁ a₂ ηU; linarith
  have K₂ : 0.9999 * (R + Q * |y|) * v ≤ K * v := by gcongr
  have RQ : 0 ≤ (R + Q * |y|) * v := by positivity
  unfold Machine.powBound
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by rw [e]; linarith)
  · have a₄ := rnd_ge b (x := b.prod 54 v K + 1 / 2 ^ 500) (by positivity)
    generalize (1 : ℝ) / 2 ^ 500 = τ at *
    rw [hU] at a₃ a₄; linarith

theorem powInputs_ge (b : Build) {rb re B v y e : ℝ} (dB : IsDouble B) (b₀ : 0 ≤ rb) (r₀ : 0 ≤ re) (hv : 0 ≤ v)
    (hB : U * v ≤ B) (hB' : 1000000 * η ≤ B) :
    B ≤ b.powInputs rb re B v y e ∧ 0.999 * (B + (rb * |e| + re * |y|) * v) ≤ b.powInputs rb re B v y e := by
  have hη := η_pos
  have hU := U_val
  have ηU := Build.η_le_U
  have y₀ := abs_nonneg y
  have e₀ := abs_nonneg e
  have pos : ∀ {n x y}, 0 ≤ x → 0 ≤ y → 0 ≤ b.prod n x y := fun {n x y} hx hy => by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  have a₁ := prod_ge b 55 b₀ e₀
  have a₂ := prod_ge b 56 r₀ y₀
  have p₁ := pos (n := 55) b₀ e₀
  have p₂ := pos (n := 56) r₀ y₀
  have a₃ := rnd_ge b (add_nonneg p₁ p₂)
  have k₀ := b.rnd_nonneg (add_nonneg p₁ p₂)
  unfold Machine.powInputs
  set K := b.rnd (b.prod 55 rb |e| + b.prod 56 re |y|)
  have a₄ := prod_ge b 57 hv k₀
  have p₃ := pos (n := 57) hv k₀
  have ge : B ≤ b.rnd (B + b.prod 57 v K) := by
    calc B = b.rnd B := (b.rnd_eq dB).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  refine ⟨ge, ?_⟩
  set I := rb * |e| + re * |y| with hI
  have I₀ : 0 ≤ I := by positivity
  have K₁ : 0.9999 * I - 4 * η ≤ K := by rw [hU] at *; linarith
  have K₂ : (0.9999 * I - 4 * η) * v ≤ K * v := by gcongr
  have ηv : η * v ≤ 1 / 1000000 * (U * v) := by
    have : η * v ≤ 1 / 1000000 * U * U * v := by gcongr; linarith
    have : 1 / 1000000 * U * U * v ≤ 1 / 1000000 * 1 * U * v := by gcongr; rw [hU]; norm_num
    linarith
  have Iv : 0 ≤ I * v := by positivity
  have Kv : 0 ≤ K * v := by positivity
  have B₀ : 0 ≤ B := le_trans (by have := U_pos; positivity) hB
  have a₅ := rnd_ge b (add_nonneg B₀ p₃)
  rw [U_val] at *; linarith

/-- The result from its parts: the polynomial's error `R`, and the exponent's, of which `Qy` and `I` enter the bound. -/
theorem pow_result' {v Y T R Qy I B : ℝ} (v₀ : 0 ≤ v) (h₁ : |v - exp Y| ≤ 1.162 * (R * v) + 4 * η)
    (h₂ : exp Y ≤ 1.001 * v + 4 * η) (R₁ : 1.4 * U ≤ R) (Q₀ : 0 ≤ Qy) (I₀ : 0 ≤ I)
    (YT : |Y - T| ≤ 1.1813 * Qy + 1.0012 * I + 1 / 2 ^ 100) (small : 1.1813 * Qy + 1.0012 * I ≤ 1 / 501)
    (g₂ : 0.998 * ((R + Qy + I) * v) + 800 * η ≤ B) : 1.39 * (U * v) ≤ B ∧ |v - exp T| ≤ 1.19 * B := by
  have hη := η_pos
  have hU := U_val
  have total := exp_total v₀ h₁ h₂ YT (by norm_num at *; linarith)
  have Rv : 1.4 * (U * v) ≤ R * v := by rw [← mul_assoc]; gcongr
  have Uv : 0 ≤ U * v := mul_nonneg U_pos.le v₀
  have Qv : 0 ≤ Qy * v := by positivity
  have Iv : 0 ≤ I * v := by positivity
  have κv : 1 / 2 ^ 100 * v ≤ 0.001 * (U * v) := by rw [← mul_assoc]; gcongr; rw [hU]; norm_num
  exact ⟨by linarith, total.trans (by linarith)⟩

theorem pow_result {v Y T R Qy I B : ℝ} (vd : IsDouble v) (v₀ : 0 ≤ v) (h₁ : |v - exp Y| ≤ 1.162 * (R * v) + 4 * η)
    (h₂ : exp Y ≤ 1.001 * v + 4 * η) (R₁ : 1.4 * U ≤ R) (Q₀ : 0 ≤ Qy) (I₀ : 0 ≤ I)
    (YT : |Y - T| ≤ 1.1813 * Qy + 1.0012 * I + 1 / 2 ^ 100) (small : 1.1813 * Qy + 1.0012 * I ≤ 1 / 501)
    (g₁ : 2 ^ (-500 : ℤ) ≤ B) (g₂ : 0.998 * ((R + Qy + I) * v) + 800 * η ≤ B) : KernelResult v B (exp T) := by
  obtain ⟨a, c⟩ := pow_result' v₀ h₁ h₂ R₁ Q₀ I₀ YT small g₂
  have Uv : 0 ≤ U * v := mul_nonneg U_pos.le v₀
  exact ⟨vd, g₁, by rw [abs_of_nonneg v₀]; linarith, c.trans (by linarith)⟩

/-- The sizes of `pow_k` at the output's target, and its constants. -/
structure PowSize where
  fine : Bool
  N : ℕ
  M : ℕ
  ERel : ℝ
  YRel : ℝ
  hN : 4 ≤ N ∧ N ≤ 13
  hM : 2 ≤ M ∧ M ≤ 9
  hE : (((if fine then expRelLo N else expRel N) : ℚ) : ℝ) ≤ 1.001 * ERel
  hY : ((powYRel fine M : ℚ) : ℝ) ≤ 1.001 * YRel
  top : YRel ≤ 1 / 2 ^ 20

/-- What the sizes say of the constants. -/
theorem powSize_rel {fine : Bool} {N : ℕ} {R : ℝ} (n₁ : 4 ≤ N) (n₂ : N ≤ 13)
    (hR : (((if fine then expRelLo N else expRel N) : ℚ) : ℝ) ≤ 1.001 * R) : 1.4 * U ≤ R := by
  have h : ((3 / 2 * u : ℚ) : ℝ) ≤ ((expRel N : ℚ) : ℝ) := by exact_mod_cast (expRel_facts n₁ n₂).2.1
  have h' : ((expRel N : ℚ) : ℝ) ≤ (((if fine then expRelLo N else expRel N) : ℚ) : ℝ) := by
    have : expRel N ≤ if fine then expRelLo N else expRel N := by
      split_ifs
      · unfold expRelLo u rExp; norm_num
      · exact le_rfl
    exact_mod_cast this
  rw [Rat.cast_mul, u_cast] at h; push_cast at h
  have := U_pos; linarith

theorem powYRel_nonneg (fine : Bool) {M : ℕ} (m₁ : 2 ≤ M) (m₂ : M ≤ 9) : (0 : ℝ) ≤ ((powYRel fine M : ℚ) : ℝ) := by
  have : (0 : ℚ) ≤ powYRel fine M := by
    unfold powYRel; split_ifs
    · have h := splitRel_facts
      have : (0 : ℚ) ≤ 10 / 100 * u := by unfold u; norm_num
      have := this.trans (h.2.1.trans h.1)
      positivity
    · have a := (logRel_facts m₁ m₂).1
      have c : (0 : ℚ) < dyadic (atanhFit M).err := (atanhFit_facts m₁ m₂).2.1
      have z : (0 : ℚ) ≤ 2 * u / (1 - zLog) := by decide +kernel
      have u₀ : (0 : ℚ) < u := by unfold u; norm_num
      unfold logRel; positivity
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **The kernel of pow keeps its bound**, at the doubles `x'` and `e'` read for `x` and `e`, unless it answers `false`: where
|y| passes 745. (Past 709 the code's value is infinite and decides nothing; here it is finite and too large to decide.) -/
theorem pow_kernel (b : Build) (size : PowSize) {x x' e e' rb re : ℝ} (hx : 0 < x) (dx : IsDouble x') (hx' : 0 < x')
    (hb : |x' - x| ≤ rb * x') (he : |e' - e| ≤ re * |e'|) (b₀ : 0 ≤ rb) (b₁ : rb ≤ 1 / 2 ^ 50) (r₀ : 0 ≤ re)
    (r₁ : re ≤ 1 / 2 ^ 50) (hbe : rb * |e'| ≤ 1.001 / 2 ^ 10) (hL : |log x'| ≤ 300000) (hE : |e'| ≤ 2 ^ 400)
    (hy : |(b.powExponent size.fine size.M x' e').1| ≤ 745) :
    KernelResult (b.powValue size.fine size.N size.M x' e')
      (b.powInputs rb re (b.powBound size.ERel size.YRel (b.powValue size.fine size.N size.M x' e')
        (b.powExponent size.fine size.M x' e').1) (b.powValue size.fine size.N size.M x' e')
        (b.powExponent size.fine size.M x' e').1 e') (exp (e * log x)) ∧ |e * log x| ≤ 747 := by
  obtain ⟨fine, N, M, R, Q, ⟨n₁, n₂⟩, ⟨m₁, m₂⟩, hR, hQ, top⟩ := size
  dsimp only at *
  have hU := U_val
  have hη := η_pos
  have ηU := Build.η_le_U
  obtain ⟨lo₁, near⟩ := powExponent_err b fine m₁ m₂ (e := e') dx hx' hL
  have move := powInput_move hx hx' hb he b₀ b₁ r₀ r₁
  have yd : IsDouble (b.powExponent fine M x' e').1 := by
    unfold Machine.powExponent; split_ifs <;> exact b.rnd_double _
  have y₀ := abs_nonneg (b.powExponent fine M x' e').1
  have E₀ := abs_nonneg e'
  have η₁ : η ≤ 1 / 2 ^ 250 := by
    have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
    rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ηE : η * |e'| ≤ 1 / 2 ^ 250 := by
    have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
    calc η * |e'| ≤ η * 2 ^ (400 : ℤ) := by gcongr; exact_mod_cast hE
      _ = 2 ^ (-675 : ℤ) := by unfold η; rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := by rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have R₁ := powSize_rel n₁ n₂ hR
  have P₀ := powYRel_nonneg fine m₁ m₂
  have Q₀ : 0 ≤ Q := by linarith
  set w := b.powExponent fine M x' e' with hw
  set v := b.powValue fine N M x' e' with hv
  have val : |v - exp (w.1 + w.2)| ≤ 1.162 * (R * v) + 4 * η ∧ 0 ≤ v ∧ exp (w.1 + w.2) ≤ 1.001 * v + 4 * η ∧ IsDouble v := by
    have R₀ : 0 ≤ R := le_trans (by have := U_pos; positivity) R₁
    cases fine
    · have z : w.2 = 0 := by rw [hw]; unfold Machine.powExponent; rw [ite_eq_right (by simp)]
      have hv' : v = b.expValue N w.1 := by rw [hv]; unfold Machine.powValue; dsimp only; rw [ite_eq_right (by simp)]
      rw [ite_eq_right (by simp)] at hR
      obtain ⟨a₁, a₂, a₃⟩ := expValue_err b n₁ n₂ yd (hy.trans (by norm_num))
      rw [← hv'] at a₁ a₂ a₃
      rw [z, add_zero]
      refine ⟨a₁.trans ?_, a₂, a₃, by rw [hv']; exact b.rnd_double _⟩
      have : ((expRel N : ℚ) : ℝ) * v ≤ 1.001 * R * v := by gcongr
      have : 0 ≤ R * v := by positivity
      linarith
    · have hv' : v = b.expValueLo N w.1 w.2 := by rw [hv]; unfold Machine.powValue; dsimp only; rw [ite_eq_left rfl]
      rw [ite_eq_left rfl] at hR
      obtain ⟨a₁, a₂, a₃⟩ := expValueLo_err b n₁ n₂ (lo := w.2) yd (hy.trans (by norm_num))
        (lo₁.trans (by rw [hU] at *; linarith))
      rw [← hv'] at a₁ a₂ a₃
      refine ⟨a₁.trans ?_, a₂, a₃, by rw [hv']; exact b.rnd_double _⟩
      have : ((expRelLo N : ℚ) : ℝ) * v ≤ 1.001 * R * v := by gcongr
      have : 0 ≤ R * v := by positivity
      linarith
  obtain ⟨v₁, v₀, v₂, vd⟩ := val
  -- the exponent's part
  set Z := e' * log x'
  set T := e * log x
  have Py : ((powYRel fine M : ℚ) : ℝ) * |w.1| ≤ 1.001 * (Q * |w.1|) := by rw [← mul_assoc]; gcongr
  have Qy : Q * |w.1| ≤ 1 / 2 ^ 20 * |w.1| := by gcongr
  have Qy₀ : 0 ≤ Q * |w.1| := by positivity
  have Z₁ : |Z| ≤ 1.0001 * |w.1| + 1 / 2 ^ 200 := by
    have : |Z| ≤ |w.1| + |w.2| + |w.1 + w.2 - Z| := by
      calc |Z| = |w.1 + w.2 - (w.1 + w.2 - Z)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [hU] at lo₁
    norm_num at η₁ ηE top lo₁ ⊢; linarith
  have reZ : re * |Z| ≤ 1.0001 * (re * |w.1|) + 1 / 2 ^ 200 := by
    calc re * |Z| ≤ re * (1.0001 * |w.1| + 1 / 2 ^ 200) := by gcongr
      _ = 1.0001 * (re * |w.1|) + re * (1 / 2 ^ 200) := by ring
      _ ≤ 1.0001 * (re * |w.1|) + 1 * (1 / 2 ^ 200) := by gcongr; exact r₁.trans (by norm_num)
      _ = _ := by rw [one_mul]
  have YT : |w.1 + w.2 - T| ≤ 1.1813 * (Q * |w.1|) + 1.0012 * (rb * |e'| + re * |w.1|) + 1 / 2 ^ 100 := by
    have : 0 ≤ re * |w.1| := by positivity
    calc _ = |(w.1 + w.2 - Z) + (Z - T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by norm_num at η₁ ηE reZ ⊢; linarith
  have rey : re * |w.1| ≤ 1 / 2 ^ 50 * 745 := by gcongr
  -- and the bound
  obtain ⟨g₁, g₂⟩ := powBound_ge b (y := w.1) R₁ Q₀ v₀
  have Rv : 1.4 * (U * v) ≤ R * v := by rw [← mul_assoc]; gcongr
  have Uv : 0 ≤ U * v := mul_nonneg U_pos.le v₀
  have Qv : 0 ≤ Q * |w.1| * v := by positivity
  have Iv : 0 ≤ (rb * |e'| + re * |w.1|) * v := by positivity
  obtain ⟨g₃, g₄⟩ := powInputs_ge b (v := v) (y := w.1) (e := e') (B := b.powBound R Q v w.1) (b.rnd_double _) b₀ r₀ v₀
    (by linarith) (le_trans (by linarith [tiny_η']) g₁)
  refine ⟨pow_result vd v₀ v₁ v₂ R₁ Qy₀ (by positivity) YT (by norm_num at *; linarith) (g₁.trans g₃) (by linarith), ?_⟩
  calc |T| = |w.1 + w.2 - (w.1 + w.2 - T)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [hU] at lo₁; norm_num at *; linarith

end Libq
