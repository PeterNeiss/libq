module

public import Libq.ExpKernel
public import Libq.Fixed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# exp stores the same result in every build

The double tier's result, `exp_core` (include/q/math/detail/cores.hpp) with `exp_fixed` (adaptive.hpp) at any precision,
and the determinism of `math::exp` onto outputs that the double-double tier does not take.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The kernel's result -/

theorem exp_int_mul_log_two (k : ℤ) : exp (k * log 2) = 2 ^ k := by
  rw [mul_comm, ← rpow_def_of_pos (by norm_num), rpow_intCast]

/-- exp moves by a small `d` as 1 + d, up to a thousandth. -/
theorem abs_exp_sub_one_le {d : ℝ} (hd : |d| ≤ 1 / 1000) : |exp d - 1| ≤ 1.001 * |d| := by
  have h := abs_exp_sub_one_sub_id_le (x := d) (by linarith)
  have : d ^ 2 ≤ 0.001 * |d| := by rw [← sq_abs]; nlinarith [abs_nonneg d]
  calc |exp d - 1| = |(exp d - 1 - d) + d| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- `exp_poly`'s error and the fit's, as `expRel` has them, without the argument's. -/
noncomputable def expPolyRel (N : ℕ) : ℝ :=
  ((hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 : ℚ) * 1.4144 + ((dyadic (expFit N).err : ℚ) : ℝ)

/-- The polynomial times a power of 2, against e^ρ·2^k for a reduced argument within `δ` of ρ. -/
theorem expPoly_err (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {r ρ δ y : ℝ} {k : ℤ} (r₁ : |r| ≤ rExp)
    (r₃ : |r - ρ| ≤ δ) (dl : δ ≤ 1 / 1000) (R₁ : expPolyRel N + δ ≤ 0.0002) (ex : y = exp ρ * 2 ^ k) :
    |b.rnd (b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0 * 2 ^ k) - y|
        ≤ 1.16 * (expPolyRel N + δ) * b.rnd (b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0 * 2 ^ k) + 4 * η
      ∧ 0 ≤ b.rnd (b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0 * 2 ^ k)
      ∧ y ≤ 1.001 * b.rnd (b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0 * 2 ^ k) + 4 * η := by
  obtain ⟨f₁, f₂, f₃⟩ := expRel_facts h₁ h₂
  have p := expHorner_err b h₁ h₂ r₁
  obtain ⟨g₁, g₂, g₃⟩ := exp_range r₁
  obtain ⟨-, e₂, e₃, -⟩ := expFit_facts h₁ h₂
  have hη := η_pos
  set q := b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0
  have f₁' : (((hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast f₁
  have e₂' : (0 : ℝ) < (dyadic (expFit N).err : ℚ) := by exact_mod_cast e₂
  have e₃' : ((dyadic (expFit N).err : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast e₃
  have a₀ : (0 : ℝ) ≤ ((hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 : ℚ) := by
    exact_mod_cast (hornerBound_nonneg _ _ (by unfold rExp; norm_num) le_rfl (fun _ => le_rfl) N 0).2
  unfold expPolyRel at R₁ ⊢
  push_cast at f₁' e₃'
  -- exp at the exact rest
  have move : |exp r - exp ρ| ≤ exp r * (1.001 * δ) := by
    have e : exp r - exp ρ = -(exp r * (exp (ρ - r) - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
    rw [abs_sub_comm] at r₃
    rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos r)]
    have := abs_exp_sub_one_le (r₃.trans dl)
    gcongr; exact this.trans (by gcongr)
  have δ₀ : 0 ≤ δ := (abs_nonneg _).trans r₃
  generalize ((dyadic (expFit N).err : ℚ) : ℝ) = E at *
  generalize (((hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 : ℚ) : ℝ) = A at *
  generalize exp r = X at *
  have X₀ : 0 < X := by linarith
  have aX : A ≤ 1.4144 * A * X := by
    have : 1 ≤ 1.4144 * X := by rw [div_le_iff₀ (by norm_num)] at g₂; linarith
    nlinarith
  -- all errors relative to X, and X to the computed q
  have total : |q - exp ρ| ≤ X * (1.4144 * A + 1.15 * E + 1.001 * δ) := by
    calc |q - exp ρ| = |(q - X) + (X - exp ρ)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (A + 1.15 * E * X) + X * (1.001 * δ) := add_le_add p move
      _ ≤ _ := by linarith
  have qX : 0.9996 * X ≤ q := by
    have := (abs_le.1 p).1
    have : E * X ≤ 1 / 10000 * X := by gcongr
    have : A * X ≤ 1 / 10000 * X := by gcongr
    linarith
  have q₀ : 0 ≤ q := by linarith
  have final : |q - exp ρ| ≤ 1.159 * (A * 1.4144 + E + δ) * q := by
    have R₀ : 0 ≤ A * 1.4144 + E + δ := by positivity
    calc _ ≤ X * (1.4144 * A + 1.15 * E + 1.001 * δ) := total
      _ ≤ X * (1.15 * (A * 1.4144 + E + δ)) := by gcongr; linarith
      _ = 0.9996 * X * (1.15 / 0.9996 * (A * 1.4144 + E + δ)) := by ring
      _ ≤ q * (1.159 * (A * 1.4144 + E + δ)) := by gcongr; norm_num
      _ = _ := by ring
  -- scaled by 2^k, with one more rounding below the normal range
  have P₀ : (0 : ℝ) < 2 ^ k := by positivity
  have qd : IsDouble q := by
    obtain ⟨n, hn⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    change IsDouble (b.horner _ _ N 0)
    subst hn; rw [Machine.horner]; exact b.rnd_double _
  have s := abs_le.1 (b.rnd_mul_zpow qd k)
  have v₀ : 0 ≤ b.rnd (q * 2 ^ k) := b.rnd_nonneg (by positivity)
  set v := b.rnd (q * 2 ^ k)
  have R₀ : 0 ≤ A * 1.4144 + E + δ := by positivity
  set R := A * 1.4144 + E + δ
  have close : |q * 2 ^ k - y| ≤ 1.159 * R * (q * 2 ^ k) := by
    rw [ex, ← sub_mul, abs_mul, abs_of_pos P₀]
    calc _ ≤ 1.159 * R * q * 2 ^ k := by gcongr
      _ = _ := by ring
  have Rv : 1.159 * R * (q * 2 ^ k) ≤ 1.159 * R * v + η := by nlinarith [s.1, s.2]
  have Rv₀ : 0 ≤ R * v := by positivity
  have Rv₁ : R * v ≤ 0.0002 * v := by gcongr
  refine ⟨?_, v₀, ?_⟩
  · calc |v - y| = |(v - q * 2 ^ k) + (q * 2 ^ k - y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ η + (1.159 * R * v + η) := add_le_add (abs_le.2 s) (close.trans Rv)
      _ ≤ _ := by linarith
  · linarith [(abs_le.1 close).1, s.1]

/-- The kernel against exp at the double that it is given. -/
theorem expValue_err (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 746) :
    |b.expValue N x - exp x| ≤ 1.16 * ((expRel N : ℚ) : ℝ) * b.expValue N x + 4 * η ∧ 0 ≤ b.expValue N x
      ∧ exp x ≤ 1.001 * b.expValue N x + 4 * η := by
  obtain ⟨r₁, -, r₃⟩ := expRest_err b hx hx'
  have rel : ((expRel N : ℚ) : ℝ) = expPolyRel N + ((u * rExp + 1100 / 2 ^ 86 : ℚ) : ℝ) := by
    rw [expRel, expPolyRel]; push_cast; ring
  have dl : ((u * rExp + 1100 / 2 ^ 86 : ℚ) : ℝ) ≤ 1 / 1000 := by
    have : (u * rExp + 1100 / 2 ^ 86 : ℚ) ≤ 1 / 1000 := by decide +kernel
    have : ((u * rExp + 1100 / 2 ^ 86 : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have R₁ : ((expRel N : ℚ) : ℝ) ≤ 0.0002 := by
    have : ((expRel N : ℚ) : ℝ) ≤ ((1 / 5000 : ℚ) : ℝ) := by exact_mod_cast (expRel_facts h₁ h₂).2.2
    push_cast at this; linarith
  rw [rel] at R₁ ⊢
  exact expPoly_err b h₁ h₂ (r₁.trans (by rw [rExp_val]; norm_num)) r₃ dl R₁ (by rw [← exp_int_mul_log_two, ← exp_add]; congr 1; ring)

/-- The bound as the code rounds it. -/
theorem expBound_ge (b : Build) {Rel v : ℝ} (hR : 0 ≤ Rel) (hv : 0 ≤ v) :
    2 ^ (-500 : ℤ) ≤ b.expBound Rel v ∧ 0.99 * (Rel * v + 2 ^ (-500 : ℤ)) ≤ b.expBound Rel v := by
  have hη := η_pos
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have h₁ : 0 ≤ Rel * v := by positivity
  have p₁ := (abs_le.1 (b.prod_err 10 Rel v)).1
  have p₀ : 0 ≤ b.prod 10 Rel v := by
    unfold Machine.prod; split_ifs
    · exact h₁
    · exact b.rnd_nonneg h₁
  unfold Machine.expBound
  rw [e]
  rw [abs_of_nonneg h₁] at p₁
  generalize b.prod 10 Rel v = P at *
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · have s₂ := (abs_le.1 (b.rnd_err (P + 2 ^ (-500 : ℤ)))).1
    rw [abs_of_nonneg (by linarith)] at s₂
    generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
    rw [U_val] at *
    linarith

/-- **The kernel of exp keeps its bound**, at the double `x'` read for the input `x`. -/
theorem exp_kernel (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {x x' : ℝ} (hx : IsDouble x') (hx' : |x'| ≤ 701) {Rel : ℝ}
    (hRel : ((expRel N : ℚ) : ℝ) ≤ 1.001 * Rel) {bound : ℝ}
    (hb : (x' = x ∧ bound = b.expBound Rel (b.expValue N x'))
      ∨ (|x' - x| ≤ 1 / 2 ^ 50 * |x'| ∧ bound = b.slopeBound (b.expBound Rel (b.expValue N x')) x' (b.expValue N x'))) :
    KernelResult (b.expValue N x') bound (exp x) := by
  obtain ⟨e₁, v₀, e₂⟩ := expValue_err b h₁ h₂ hx (hx'.trans (by norm_num))
  have rU : 1.4 * U ≤ Rel := by
    have h : ((3 / 2 * u : ℚ) : ℝ) ≤ ((expRel N : ℚ) : ℝ) := by exact_mod_cast (expRel_facts h₁ h₂).2.1
    rw [Rat.cast_mul, u_cast] at h; push_cast at h
    have := U_pos; linarith
  have R₀ : 0 ≤ Rel := le_trans (by have := U_pos; positivity) rU
  obtain ⟨t₁, t₂⟩ := expBound_ge b R₀ v₀
  have vd : IsDouble (b.expValue N x') := b.rnd_double _
  have hη := η_pos
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have Bd : IsDouble (b.expBound Rel (b.expValue N x')) := b.rnd_double _
  set v := b.expValue N x'
  set B := b.expBound Rel v
  have Uv : 1.4 * (U * v) ≤ Rel * v := by
    calc _ = 1.4 * U * v := by ring
      _ ≤ _ := by gcongr
  have Rv : 1.16 * ((expRel N : ℚ) : ℝ) * v ≤ 1.162 * (Rel * v) := by
    calc _ ≤ 1.16 * (1.001 * Rel) * v := by gcongr
      _ ≤ _ := by have : 0 ≤ Rel * v := by positivity
                  linarith
  have UV₀ : 0 ≤ U * v := mul_nonneg U_pos.le v₀
  have B₁ : U * |v| ≤ B := by rw [abs_of_nonneg v₀]; linarith
  have B₂ : |v - exp x'| ≤ 1.18 * B := by linarith
  rcases hb with ⟨rfl, rfl⟩ | ⟨hi, rfl⟩
  · exact ⟨vd, t₁, B₁, by linarith⟩
  · -- the input's rounding moves exp by as much, relatively, and the code adds that
    have X₀ : 0 ≤ 1 / 2 ^ 50 * |x'| := by positivity
    have X₁ : 1 / 2 ^ 50 * |x'| ≤ 1 / 1000 := by
      calc _ ≤ 1 / 2 ^ 50 * (701 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    have m : |exp x' - exp x| ≤ exp x' * (1.001 * (1 / 2 ^ 50 * |x'|)) := by
      have e : exp x' - exp x = -(exp x' * (exp (x - x') - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
      rw [abs_sub_comm] at hi
      rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos x')]
      have := abs_exp_sub_one_le (hi.trans X₁)
      gcongr; exact this.trans (by gcongr)
    have r := abs_le.1 (b.rnd_err (1 / 2 ^ 50 * |x'|))
    rw [abs_of_nonneg X₀] at r
    have r₀ := b.rnd_nonneg X₀
    have q₁ := abs_le.1 (b.prod_err 12 (b.rnd (1 / 2 ^ 50 * |x'|)) |v|)
    have q₀ : 0 ≤ b.prod 12 (b.rnd (1 / 2 ^ 50 * |x'|)) |v| := by
      unfold Machine.prod; split_ifs
      · positivity
      · exact b.rnd_nonneg (by positivity)
    rw [abs_of_nonneg (by positivity)] at q₁
    unfold Machine.slopeBound
    rw [abs_of_nonneg v₀] at *
    generalize b.prod 12 (b.rnd (1 / 2 ^ 50 * |x'|)) v = Q at *
    generalize b.rnd (1 / 2 ^ 50 * |x'|) = X' at *
    generalize 1 / 2 ^ 50 * |x'| = X at *
    have ge : B ≤ b.rnd (B + Q) := by
      calc B = b.rnd B := (b.rnd_eq Bd).symm
        _ ≤ _ := b.rnd_mono (by linarith)
    have s := (abs_le.1 (b.rnd_err (B + Q))).1
    rw [abs_of_nonneg (by linarith)] at s
    -- X·v from below
    have xv : X * v ≤ X' * v + (U * (X * v) + η * v) := by nlinarith [r.1]
    have ηv : η * v ≤ 1 / 2 ^ 200 * v := by
      gcongr; unfold η
      have : (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) := by rw [zpow_neg, one_div]; rfl
      rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have Xv₀ : 0 ≤ X * v := by positivity
    have Xv₁ : X' * v ≤ Q + (U * (X' * v) + η) := by linarith [q₁.1]
    have Xv₂ : 0 ≤ X' * v := by positivity
    have tv : (1 : ℝ) / 2 ^ 200 * v ≤ 0.001 * (U * v) := by
      rw [U_val]; norm_num; linarith
    have mv : exp x' * (1.001 * X) ≤ 1.003 * (X * v) + η := by
      have : exp x' * (1.001 * X) ≤ (1.001 * v + 4 * η) * (1.001 * X) := by gcongr
      have : η * X ≤ η * (1 / 1000) := by gcongr
      linarith
    refine ⟨vd, t₁.trans ge, by rw [abs_of_nonneg v₀]; linarith, ?_⟩
    have tri : |v - exp x| ≤ |v - exp x'| + |exp x' - exp x| := by
      calc |v - exp x| = |(v - exp x') + (exp x' - exp x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
    rw [U_val] at *
    linarith

/-! ## The integer path -/

/-- `horner` for exp's series: `Σ_{i≤n} x^i / (j + i)!`, each product truncated. -/
def expSeriesQ (x : ℤ) (S : ℕ) : ℕ → ℕ → ℤ
  | 0, j => coefQ j.factorial S
  | n + 1, j => coefQ j.factorial S + truncDiv (expSeriesQ x S n (j + 1) * x) (2 ^ S)

/-- `series_terms` for exp: the first term left out, `0.36^(n+1) / (n+1)!`, is below `2^-(S+3)` as `lastTerm` has it. -/
def expLastTerm (S n : ℕ) : Prop := (9 / 25 : ℚ) ^ (n + 1) / (n + 1).factorial < 1 / 2 ^ (S + 4)
instance (S n : ℕ) : Decidable (expLastTerm S n) := inferInstanceAs (Decidable (_ < _))
def expTerms (S : ℕ) : ℕ := ((List.range (S + 4)).find? fun n => expLastTerm S n).getD (S + 4)

/-- The power of 2 that an argument `t` at scale `2^S` leaves out: `t/ln 2` to the nearest. -/
def expSteps (S : ℕ) (t : ℤ) : ℤ := nearDiv (truncDiv (t * log2eQ S) (2 ^ S)) (2 ^ S)

/-- `exp_fixed` of `t` at scale `2^S`, within `dt` units: values past `2^KMax` get a stand-in far above the output, values
below `2^-(S+1)` an interval from 0. -/
def expFixed (KMax S dt : ℕ) (t : ℤ) : Approx :=
  let k := expSteps S t
  if (KMax : ℤ) < k then ⟨1, -(KMax + 2), 0⟩
  else if k < -(S + 2) then ⟨1, S + 2, 1⟩
  else ⟨expSeriesQ (t - k * ln2Q S) S (expTerms S) 0, S - k, 8 + 2 * (dt + k.natAbs + 1)⟩

/-- `exp_core::run<W>`. -/
def expCore (KMax : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  expFixed KMax (W + 8 + KMax) 1 (nearDiv (x.num * 2 ^ (W + 8 + KMax)) x.den)

theorem expTerms_spec (S : ℕ) : expLastTerm S (expTerms S) := by
  unfold expTerms
  cases hf : (List.range (S + 4)).find? fun n => expLastTerm S n with
  | some n => simpa using List.find?_some hf
  | none =>
    rw [Option.getD_none, expLastTerm]
    have f : ((2 ^ (S + 4) : ℕ) : ℚ) ≤ (S + 4 + 1).factorial := by exact_mod_cast two_pow_le_factorial (S + 4)
    push_cast at f
    calc (9 / 25 : ℚ) ^ (S + 4 + 1) / (S + 4 + 1).factorial ≤ (9 / 25) ^ 1 / 2 ^ (S + 4) := by
          gcongr ?_ / ?_; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 / 2 ^ (S + 4) := by gcongr; norm_num

noncomputable def expTail (y : ℝ) : ℕ → ℕ → ℝ
  | 0, j => 1 / j.factorial
  | n + 1, j => 1 / j.factorial + expTail y n (j + 1) * y

theorem expTail_eq (y : ℝ) (n j : ℕ) : expTail y n j = ∑ i ∈ range (n + 1), y ^ i / (j + i).factorial := by
  induction n generalizing j with
  | zero => simp [expTail]
  | succ n ih =>
    rw [expTail, ih, sum_range_succ' _ (n + 1), sum_mul, add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by ring, pow_succ]; ring

theorem expSeriesQ_err {S : ℕ} {x : ℤ} {y : ℝ} (hy : |y| ≤ 0.36) (hx : (x : ℝ) = y * 2 ^ S) (n j : ℕ) :
    |(expSeriesQ x S n j : ℝ) - expTail y n j * 2 ^ S| ≤ 2.5 ∧ |expTail y n j| ≤ 1.6 := by
  have s₁ : (0 : ℝ) < 2 ^ S := by positivity
  have one : ∀ j : ℕ, |(1 : ℝ) / j.factorial| ≤ 1 := fun j => by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos j) (by positivity)
  induction n generalizing j with
  | zero =>
    have h := coefQ_err (Nat.factorial_pos j) S
    have e : (1 : ℝ) / j.factorial * 2 ^ S = 2 ^ S / j.factorial := by ring
    rw [expSeriesQ, expTail, e]; exact ⟨by linarith, by linarith [one j]⟩
  | succ n ih =>
    have h := coefQ_err (Nat.factorial_pos j) S
    obtain ⟨i, b⟩ := ih (j + 1)
    have t := truncDiv_err (expSeriesQ x S n (j + 1) * x) (d := 2 ^ S) (by positivity)
    rw [expSeriesQ, expTail]
    push_cast at t ⊢
    rw [hx] at t
    generalize (expSeriesQ x S n (j + 1) : ℝ) = p at *
    generalize expTail y n (j + 1) = A at *
    generalize (truncDiv _ _ : ℝ) = c at *
    rw [show p * (y * 2 ^ S) / 2 ^ S = p * y by field_simp] at t
    constructor
    · have m : |(p - A * 2 ^ S) * y| ≤ 2.5 * 0.36 := by rw [abs_mul]; gcongr
      have e : (coefQ j.factorial S : ℝ) + c - (1 / j.factorial + A * y) * 2 ^ S
          = (coefQ j.factorial S - 2 ^ S / j.factorial) + (c - p * y) + (p - A * 2 ^ S) * y := by ring
      rw [e]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    · have m : |A * y| ≤ 1.6 * 0.36 := by rw [abs_mul]; gcongr
      exact (abs_add_le _ _).trans (by linarith [one j])

/-- `exp_series` at a fixed-point argument within `dr` units of ρ. -/
theorem expSeries_run {S : ℕ} {t : ℤ} {ρ dr : ℝ} (hρ : |ρ| ≤ 0.35) (ht : |(t : ℝ) - ρ * 2 ^ S| ≤ dr)
    (hd : dr ≤ 2 ^ S / 1000) : |(expSeriesQ t S (expTerms S) 0 : ℝ) - exp ρ * 2 ^ S| ≤ 1.43 * dr + 2.75
      ∧ 0.69 ≤ exp ρ ∧ exp ρ ≤ 1.42 := by
  obtain ⟨r₂, r₃⟩ := abs_le.1 hρ
  set D : ℝ := 2 ^ S with hD
  have D₀ : 0 < D := by positivity
  have dr₀ := (abs_nonneg _).trans ht
  set r : ℝ := (t : ℝ) / D with hr
  have rD : (t : ℝ) = r * D := by rw [hr]; field_simp
  have rρ : |r - ρ| * D ≤ dr := by
    calc |r - ρ| * D = |r * D - ρ * D| := by rw [← sub_mul, abs_mul, abs_of_pos D₀]
      _ ≤ dr := by rw [← rD]; exact ht
  have rρ' : |r - ρ| ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    nlinarith
  have r₄ : |r| ≤ 0.36 := by
    calc |r| = |(r - ρ) + ρ| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  obtain ⟨se, -⟩ := expSeriesQ_err (S := S) r₄ rD (expTerms S) 0
  have last := expTerms_spec S
  generalize expTerms S = n at *
  generalize (expSeriesQ _ S n 0) = v at *
  have tail : expTail r n 0 = ∑ m ∈ range (n + 1), r ^ m / m.factorial := by
    rw [expTail_eq]; refine sum_congr rfl fun i _ => by rw [zero_add]
  have cut : |exp r - expTail r n 0| * D ≤ 1 / 4 := by
    have h := exp_bound (x := r) (by linarith) (n := n + 1) (by omega)
    rw [← tail] at h
    have l' : ((9 / 25 : ℝ)) ^ (n + 1) / (n + 1).factorial < 1 / 2 ^ (S + 3) := by
      have : (((9 / 25 : ℚ) ^ (n + 1) / (n + 1).factorial : ℚ) : ℝ) < ((1 / 2 ^ (S + 3) : ℚ) : ℝ) := Rat.cast_lt.2 (of_half last)
      push_cast at this; exact this
    have two : (((n + 1).succ : ℕ) : ℝ) / ((n + 1).factorial * ((n + 1 : ℕ) : ℝ)) ≤ 2 * (1 / (n + 1).factorial) := by
      rw [div_le_iff₀ (by positivity)]
      have f₀ : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc _ ≤ |r| ^ (n + 1) * (((n + 1).succ : ℕ) / ((n + 1).factorial * ((n + 1 : ℕ) : ℝ))) * D := by gcongr
      _ ≤ (9 / 25 : ℝ) ^ (n + 1) * (2 * (1 / (n + 1).factorial)) * D := by gcongr; linarith
      _ = 2 * ((9 / 25 : ℝ) ^ (n + 1) / (n + 1).factorial) * D := by ring
      _ ≤ 2 * (1 / 2 ^ (S + 3)) * D := by gcongr
      _ = 1 / 4 := by rw [hD, pow_add]; field_simp; norm_num
  have range : 0.69 ≤ exp ρ ∧ exp ρ ≤ 1.42 := by
    have h := abs_le.1 (exp_bound (x := 7 / 20) (by norm_num [abs_le]) (n := 8) (by norm_num))
    norm_num [sum_range_succ, Nat.factorial] at h
    have up : exp ρ ≤ exp (7 / 20) := exp_le_exp.2 (by linarith)
    have dn : exp (-(7 / 20)) ≤ exp ρ := exp_le_exp.2 (by linarith)
    rw [exp_neg] at dn
    refine ⟨le_trans ?_ dn, by linarith⟩
    rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; norm_num; linarith
  have move : |exp r - exp ρ| * D ≤ 1.43 * dr := by
    have e : exp r - exp ρ = exp ρ * (exp (r - ρ) - 1) := by
      rw [mul_sub, ← exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos (exp_pos _)]
    have := abs_exp_sub_one_le rρ'
    calc _ ≤ 1.42 * (1.001 * |r - ρ|) * D := by gcongr; exact range.2
      _ = 1.42 * 1.001 * (|r - ρ| * D) := by ring
      _ ≤ 1.42 * 1.001 * dr := by gcongr
      _ ≤ _ := by linarith
  refine ⟨?_, range⟩
  have g : (v : ℝ) - exp ρ * D = (exp r - exp ρ) * D - (exp r - expTail r n 0) * D + (v - expTail r n 0 * D) := by ring
  rw [g]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos D₀]
  linarith

/-- **The reduction**, for an argument within `dt` units of `x`, `|x| ≤ 2^16`: `k` is the integer nearest x/ln 2, and the
rest is as near as `dt + |k|` units. -/
theorem expSteps_spec {S : ℕ} (hS : 24 ≤ S) {x : ℝ} (hx : |x| ≤ 65536) {dt : ℝ} (hd : dt ≤ 300) {t : ℤ}
    (e₁ : |(t : ℝ) - x * 2 ^ S| ≤ dt) :
    |(expSteps S t : ℝ) - x * (1 / log 2)| ≤ 0.5044 ∧ |x - expSteps S t * log 2| ≤ 0.35
      ∧ |((t - expSteps S t * ln2Q S : ℤ) : ℝ) - (x - expSteps S t * log 2) * 2 ^ S| ≤ dt + |(expSteps S t : ℝ)|
      ∧ |(expSteps S t : ℝ)| ≤ 1.4427 * |x| + 0.5044 := by
  set k := expSteps S t with hk
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have s₁ : (16777216 : ℝ) ≤ 2 ^ S := by
    calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have e₂ := log2eQ_err S
  have e₃ := ln2Q_err (W := S) (by omega)
  have e₄ := truncDiv_err (t * log2eQ S) (d := 2 ^ S) (by positivity)
  have e₅ := nearDiv_err (truncDiv (t * log2eQ S) (2 ^ S)) (d := 2 ^ S) (by positivity)
  change |((k : ℤ) : ℝ) - _| ≤ _ at e₅
  push_cast at e₄ e₅
  set D : ℝ := 2 ^ S with hD
  have D₀ : 0 < D := by linarith
  set L := log 2
  have L₀ : 0 < L := by linarith
  have c₁ : 1 / L ≤ 1.4427 := by rw [div_le_iff₀ L₀]; linarith
  have c₀ : 0 < 1 / L := by positivity
  have cL : 1 / L * L = 1 := by field_simp
  set c := 1 / L
  generalize (log2eQ S : ℝ) = q at *
  generalize (truncDiv _ _ : ℝ) = g at *
  -- k against x / ln 2
  have m₁ : |(t : ℝ) * q / D - x * c * D| ≤ 72523 := by
    have e : (t : ℝ) * q / D - x * c * D = ((t - x * D) * q + x * D * (q - c * D)) / D := by field_simp; ring
    rw [e, abs_div, abs_of_pos D₀, div_le_iff₀ D₀]
    have q₁ : |q| ≤ 1.4428 * D := by
      calc |q| = |(q - c * D) + c * D| := by congr 1; ring
        _ ≤ |q - c * D| + |c * D| := abs_add_le _ _
        _ ≤ 1.1 + 1.4427 * D := by rw [abs_of_pos (by positivity : 0 < c * D)]; gcongr
        _ ≤ _ := by linarith
    calc _ ≤ |(t - x * D) * q| + |x * D * (q - c * D)| := abs_add_le _ _
      _ = |t - x * D| * |q| + |x| * D * |q - c * D| := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos D₀]
      _ ≤ 300 * (1.4428 * D) + 65536 * D * 1.1 := by
        have := e₁.trans hd; gcongr
      _ ≤ _ := by linarith
  have k₁ : |(k : ℝ) - x * c| ≤ 0.5044 := by
    have e : (k : ℝ) - x * c = (k - g / D) + ((g - t * q / D) + (t * q / D - x * c * D)) / D := by field_simp; ring
    rw [e]
    have : |((g - t * q / D) + (t * q / D - x * c * D)) / D| ≤ 0.0044 := by
      rw [abs_div, abs_of_pos D₀, div_le_iff₀ D₀]
      exact (abs_add_le _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨k₁, ?_, ?_, ?_⟩
  · have e : x - k * L = -((k - x * c) * L) := by
      have : x = x * c * L := by rw [mul_assoc, cL, mul_one]
      linarith
    rw [e, abs_neg, abs_mul, abs_of_pos L₀]
    calc _ ≤ 0.5044 * L := by gcongr
      _ ≤ _ := by linarith
  · have e : ((t - k * ln2Q S : ℤ) : ℝ) - (x - k * L) * D = (t - x * D) - k * (ln2Q S - L * D) := by push_cast; ring
    calc _ ≤ |(t : ℝ) - x * D| + |(k : ℝ) * (ln2Q S - L * D)| := by rw [e]; exact abs_sub _ _
      _ ≤ dt + |(k : ℝ)| * 1 := by rw [abs_mul]; gcongr
      _ = _ := by ring
  · have : |x * c| ≤ |x| * 1.4427 := by rw [abs_mul, abs_of_pos c₀]; gcongr
    have : |(k : ℝ)| ≤ |(k : ℝ) - x * c| + |x * c| := by
      calc |(k : ℝ)| = |(k - x * c) + x * c| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith

theorem two_pow_past {n : ℕ} (hn : 24 ≤ n) : (n + 400) * 1000 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.pow_succ]; linarith

set_option maxHeartbeats 1000000 in
/-- What `exp_fixed` gives for `|x| ≤ 2^16`: a stand-in only past `2^KMax`, another one only below the scale, and else a
value within its error, which is small against it. -/
theorem expFixed_cases {KMax S dt : ℕ} (hS : KMax + 24 ≤ S) {x : ℝ} (hx : |x| ≤ 65536) (hd : dt ≤ 300) {t : ℤ}
    (e₁ : |(t : ℝ) - x * 2 ^ S| ≤ dt) :
    ((expFixed KMax S dt t) = ⟨1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ exp x)
      ∨ ((expFixed KMax S dt t) = ⟨1, S + 2, 1⟩ ∧ exp x ≤ 2 ^ (-(S + 2 : ℤ)))
      ∨ ((expFixed KMax S dt t).Holds (exp x) ∧ (expFixed KMax S dt t).error ≤ 14 + 2 * dt + 2 * S
        ∧ (expFixed KMax S dt t).error ≠ 2 ^ 64 - 1 ∧ exp x ≤ 2 ^ (KMax + 1)
        ∧ 2 ^ (-(expFixed KMax S dt t).scale) ≤ 1.5 * 2 ^ (-(S : ℤ)) * exp x) := by
  unfold expFixed
  dsimp only
  obtain ⟨k₁, r₁, err, k₄⟩ := expSteps_spec (by omega : 24 ≤ S) hx (by exact_mod_cast hd : (dt : ℝ) ≤ 300) e₁
  have hd' : (dt : ℝ) ≤ 300 := by exact_mod_cast hd
  set k := expSteps S t
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have s₁ : (16777216 : ℝ) ≤ 2 ^ S := by
    calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  set D : ℝ := 2 ^ S with hD
  have D₀ : 0 < D := by linarith
  set L := log 2
  have L₀ : 0 < L := by linarith
  have cL : 1 / L * L = 1 := by field_simp
  set c := 1 / L
  obtain ⟨k₂, k₃⟩ := abs_le.1 k₁
  have xc : x = x * c * L := by rw [mul_assoc, cL, mul_one]
  have ex : exp x = exp (x - k * L) * 2 ^ k := by rw [← exp_int_mul_log_two, ← exp_add]; congr 1; ring
  obtain ⟨r₂, r₃⟩ := abs_le.1 r₁
  split_ifs with h₁ h₂
  · left
    refine ⟨rfl, ?_⟩
    have h₁' : (KMax : ℝ) + 1 ≤ k := by exact_mod_cast h₁
    have : ((KMax : ℤ) : ℝ) * L ≤ x := by push_cast; nlinarith
    calc (2 : ℝ) ^ KMax = exp (((KMax : ℤ) : ℝ) * L) := by rw [exp_int_mul_log_two, zpow_natCast]
      _ ≤ _ := exp_le_exp.2 this
  · right; left
    have h₂' : (k : ℝ) + 1 ≤ -(S + 2) := by exact_mod_cast h₂
    have : x ≤ ((-(S + 2 : ℤ) : ℤ) : ℝ) * L := by push_cast; nlinarith
    exact ⟨rfl, by rw [← exp_int_mul_log_two]; exact exp_le_exp.2 this⟩
  · right; right
    have h₁' : (k : ℝ) ≤ KMax := by exact_mod_cast not_lt.1 h₁
    have h₂' : -(S + 2 : ℝ) ≤ k := by exact_mod_cast not_lt.1 h₂
    have kn : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have kS : |(k : ℝ)| ≤ S + 2 := abs_le.2 ⟨by linarith, by
      have : (KMax : ℝ) + 24 ≤ S := by exact_mod_cast hS
      linarith⟩
    obtain ⟨se, range⟩ := expSeries_run r₁ err (by
      have : (S : ℝ) + 400 ≤ 2 ^ S / 1000 := by
        have g : (((S + 400) * 1000 : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := Nat.cast_le.2 (two_pow_past (by omega))
        rw [le_div_iff₀ (by norm_num)]
        push_cast at g; exact g
      linarith)
    generalize (expSeriesQ _ S (expTerms S) 0) = v at *
    have sc : (2 : ℝ) ^ ((S : ℤ) - k) = D * 2 ^ (-k) := by rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast]
    have kk : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
    refine ⟨?_, ?_, by dsimp only; omega, ?_, ?_⟩
    rotate_left 2
    · rw [ex]
      have : (2 : ℝ) ^ k ≤ 2 ^ (KMax : ℤ) := zpow_le_zpow_right₀ (by norm_num) (not_lt.1 h₁)
      calc _ ≤ 2 * (2 : ℝ) ^ (KMax : ℤ) := mul_le_mul (by linarith [range.2]) this (by positivity) (by norm_num)
        _ = _ := by rw [zpow_natCast, pow_succ]; ring
    rotate_right 2
    · unfold Approx.Holds
      dsimp only
      have e : exp x * 2 ^ ((S : ℤ) - k) = exp (x - k * L) * D := by
        rw [ex, sc]; calc _ = exp (x - k * L) * D * (2 ^ k * 2 ^ (-k)) := by ring
                       _ = _ := by rw [kk, mul_one]
      rw [e]
      rw [abs_sub_comm]; push_cast; rw [kn]
      exact se.trans (by linarith [abs_nonneg (k : ℝ)])
    · dsimp only
      have : k.natAbs ≤ S + 2 := by rw [← kn] at kS; exact_mod_cast kS
      omega
    · dsimp only
      rw [neg_sub, sub_eq_add_neg, zpow_add₀ (by norm_num), ex]
      have p₁ : (0 : ℝ) < 2 ^ k := by positivity
      have p₂ : (0 : ℝ) < 2 ^ (-(S : ℤ)) := by positivity
      calc (2 : ℝ) ^ k * 2 ^ (-(S : ℤ)) = 1 * (2 ^ k * 2 ^ (-(S : ℤ))) := by ring
        _ ≤ 1.5 * exp (x - k * L) * (2 ^ k * 2 ^ (-(S : ℤ))) := by gcongr; linarith [range.1]
        _ = _ := by ring

/-- The stand-in below the scale holds every value there. -/
theorem below_holds {S : ℕ} {y : ℝ} (y₀ : 0 < y) (h : y ≤ 2 ^ (-(S + 2 : ℤ))) : (⟨1, S + 2, 1⟩ : Approx).Holds y := by
  unfold Approx.Holds
  dsimp only
  have z : (2 : ℝ) ^ (-(S + 2 : ℤ)) * 2 ^ (S + 2 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have p : (0 : ℝ) < 2 ^ (S + 2 : ℤ) := by positivity
  have up : y * 2 ^ (S + 2 : ℤ) ≤ 1 := by rw [← z]; gcongr
  have lo : 0 < y * 2 ^ (S + 2 : ℤ) := mul_pos y₀ p
  push_cast; rw [abs_le]; constructor <;> linarith

/-- The same without the stand-in below the scale: a value within its error, which is small unless `x` lies there. -/
theorem expFixed_spec {KMax S dt : ℕ} (hS : KMax + 24 ≤ S) {x : ℝ} (hx : |x| ≤ 1024) (hd : dt ≤ 300) {t : ℤ}
    (e₁ : |(t : ℝ) - x * 2 ^ S| ≤ dt) :
    ((expFixed KMax S dt t) = ⟨1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ exp x)
      ∨ ((expFixed KMax S dt t).Holds (exp x) ∧ (expFixed KMax S dt t).error ≤ 10 + 2 * dt + 2 * (S + 1492)
        ∧ (expFixed KMax S dt t).error ≠ 2 ^ 64 - 1 ∧ exp x ≤ 2 ^ (KMax + 1)
        ∧ (-(S + 1 : ℝ) * log 2 ≤ x → 2 ^ (-(expFixed KMax S dt t).scale) ≤ 1.5 * 2 ^ (-(S : ℤ)) * exp x)) := by
  rcases expFixed_cases hS (hx.trans (by norm_num)) hd e₁ with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₅, h₃, h₄⟩
  · exact .inl h
  · right
    rw [h₁]
    refine ⟨below_holds (exp_pos x) h₂, by dsimp only; omega, by norm_num, ?_, fun h => ?_⟩
    · exact h₂.trans ((zpow_le_one_of_nonpos₀ (by norm_num) (by omega)).trans (one_le_pow₀ (by norm_num)))
    · exfalso
      rw [← exp_int_mul_log_two, exp_le_exp] at h₂
      push_cast at h₂
      linarith [log_two_gt_d9]
  · exact .inr ⟨h₁, by omega, h₅, h₃, fun _ => h₄⟩

theorem expCore_spec (KMax : ℕ) {W : ℕ} (hW : 16 ≤ W) {x : ℚ} (hx : |(x : ℝ)| ≤ 1024) :
    ((expCore KMax x W) = ⟨1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ exp x)
      ∨ ((expCore KMax x W).Holds (exp x) ∧ (expCore KMax x W).error ≤ 12 + 2 * (W + KMax + 1500)
        ∧ (expCore KMax x W).error ≠ 2 ^ 64 - 1 ∧ exp x ≤ 2 ^ (KMax + 1)
        ∧ (-(W + 8 + KMax + 1 : ℝ) * log 2 ≤ x →
            2 ^ (-(expCore KMax x W).scale) ≤ 1.5 * 2 ^ (-((W + 8 + KMax : ℕ) : ℤ)) * exp x)) := by
  have h := nearDiv_err (x.num * 2 ^ (W + 8 + KMax)) x.den_pos
  have d₀ : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  have e : ((x.num * 2 ^ (W + 8 + KMax) : ℤ) : ℝ) / x.den = x * 2 ^ (W + 8 + KMax) := by
    rw [Rat.cast_def x]; push_cast; field_simp
  rw [e] at h
  rcases expFixed_spec (by omega : KMax + 24 ≤ W + 8 + KMax) hx (dt := 1) (by norm_num) (h.trans (by norm_num)) with h | ⟨h₁, h₂, h₃, h₄, h₅⟩
  · exact .inl h
  · exact .inr ⟨h₁, le_trans h₂ (by omega), h₃, h₄, fun h => h₅ (by push_cast; exact h)⟩

end Libq
