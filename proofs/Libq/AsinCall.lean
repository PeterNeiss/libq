module

public import Libq.AsinRes
public import Libq.QuickArc
public import Libq.InvHypCall

/-!
# asin and acos store the same result in every build

Calls of `math::asin` and `math::acos`, with the kernels of both tiers and the integer path: no open hypothesis.
asin is exact at 0 and acos at 1; elsewhere the value is at least 2^-(bits + 2) from 0, and the deep step's precision
resolves it. The tiers leave a call where the code's slope is no number or infinite (`asinPole`, `ddAsinFar`).
-/

@[expose] public section

namespace Libq
open Real

/-! ## The call -/

/-- `math::asin` (acos false) or `math::acos` (acos true) of x. -/
noncomputable def arcCall (acos : Bool) (x : ℚ) (bits W : ℕ) (quick : ℕ → Quick) : Call where
  y := arcFn acos x
  exact := if (if acos then x = 1 else x = 0) then some 0 else none
  steps := steps (arcsinCore acos x) quick (precisions W bits)

/-! ## The values' distance from 0 -/

theorem arcsin_gap {x : ℚ} (h : x ≠ 0) (x₁ : |(x : ℝ)| ≤ 1) {bits : ℕ} (hd : x.den ≤ 2 ^ bits) :
    1 / 2 ^ (bits + 2) ≤ |arcsin x| := by
  have f := rat_far h hd
  have k : |(x : ℝ)| ≤ |arcsin x| := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 x₁
    rcases le_total 0 (x : ℝ) with h₀ | h₀
    · rw [abs_of_nonneg h₀, abs_of_nonneg (arcsin_nonneg.2 h₀)]; exact le_arcsin_self h₀ a₂
    · rw [abs_of_nonpos h₀, abs_of_nonpos (arcsin_nonpos.2 h₀)]
      have := le_arcsin_self (x := -x) (by linarith) (by linarith)
      rw [arcsin_neg] at this; linarith
  have : (1 : ℝ) / 2 ^ (bits + 2) ≤ 1 / 2 ^ bits := by gcongr <;> norm_num
  linarith

theorem arccos_gap {x : ℚ} (h : x ≠ 1) (x₁ : |(x : ℝ)| ≤ 1) {bits : ℕ} (hd : x.den ≤ 2 ^ bits) :
    1 / 2 ^ (bits + 2) ≤ |arccos x| := by
  have hd' : (1 - x).den ≤ 2 ^ bits := by
    have d := Rat.sub_den_dvd 1 x
    rw [show (1 : ℚ).den = 1 from rfl, one_mul] at d
    exact (Nat.le_of_dvd x.den_pos d).trans hd
  have f := rat_far (sub_ne_zero.2 h.symm) hd'
  push_cast at f
  obtain ⟨a₁, a₂⟩ := abs_le.1 x₁
  rw [abs_of_nonneg (by linarith)] at f
  set θ := arccos (x : ℝ)
  have θ₀ : 0 ≤ θ := arccos_nonneg _
  have c : cos θ = x := cos_arccos (by linarith) a₂
  have q := one_sub_sq_div_two_le_cos (x := θ)
  rw [c] at q
  rw [abs_of_nonneg θ₀]
  by_contra hθ
  push Not at hθ
  have t₁ : (1 : ℝ) / 2 ^ (bits + 2) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have t₂ : θ ^ 2 ≤ 1 / 2 ^ (bits + 2) := by nlinarith
  have e : (1 : ℝ) / 2 ^ (bits + 2) = 1 / 4 * (1 / 2 ^ bits) := by rw [pow_add]; field_simp; norm_num
  have : (0 : ℝ) < 1 / 2 ^ bits := by positivity
  linarith

/-! ## The two functions -/

/-- **asin (acos false) and acos (acos true) store the same result in every build**, for x in [−1, 1] with
`x.den ≤ 2^bits` (`input_bits` holds a magnitude's and a denominator's). The double tier reads any x; the double-double
tier one that is 0 or past 2^-256 in magnitude. Both skip the range check where the output holds [−2, 2] for asin,
[−4, 4] for acos (`inRange`). -/
theorem arc_determinism (acos : Bool) {o : Out} {inRange : Bool}
    (hr : inRange = true → o.first ≤ o.index (if acos then -4 else -2) ∧ o.index (if acos then 4 else 2) ≤ o.last)
    {x : ℚ} (x₁ : |(x : ℝ)| ≤ 1) {bits W : ℕ} (hb : bits ≤ 2048) (hd : x.den ≤ 2 ^ bits) (hW : 16 ≤ W) (hW' : W ≤ 1024)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AsinSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x)
    {dd : Bool} (ddSize : DdAsinSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|))
    {qu : Bool} {qMargin qBound limit : ℝ} (hqu : qu = true → dd = true ∧ QuickUse o x lo hi qMargin qBound limit 1.5e-21 1.45e-21)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (arcCall acos x bits W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬asinPole rd (rd.double b x)
        ∧ (b.fpDecide o (if acos then acosFpValue b size x rd else asinFpValue b size x rd)
          (if acos then acosAttemptBound b size x rd else asinAttemptBound b size x rd)).bind (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, ¬ddAsinFar b x ddRd
        ∧ b.ddAnswer o inRange lo hi margin (ddArcValue b acos x ddRd full) (ddArcBound b ddSize x ddRd full) = some s)
      ∨ (qu = true ∧ b.QuickAnswers o inRange lo hi qMargin qBound limit (b.quickArcParts acos (x : ℝ)) s))
    (b₁ b₂ : Build) : (arcCall acos x bits W quick).result o fast b₁ = (arcCall acos x bits W quick).result o fast b₂ := by
  have holds : inRange = true → o.Holds (arcCall acos x bits W quick).y := fun hi => by
    have π₁ := pi_lt_d2; have π₀ := pi_pos
    have a : (if acos then -4 else -2 : ℝ) ≤ arcFn acos x ∧ arcFn acos x ≤ (if acos then 4 else 2) := by
      unfold arcFn
      cases acos
      · simp only [Bool.false_eq_true, ite_false]
        constructor <;> linarith [neg_pi_div_two_le_arcsin (x : ℝ), arcsin_le_pi_div_two (x : ℝ)]
      · simp only [ite_true]
        constructor <;> linarith [arccos_nonneg (x : ℝ), arccos_le_pi (x : ℝ)]
    obtain ⟨r₁, r₂⟩ := hr hi
    exact ⟨r₁.trans (o.index_mono a.1), (o.index_mono a.2).trans r₂⟩
  refine ahyp_frame (c := arcCall acos x bits W quick) (inRange := inRange) rfl hW hb hf'
    (fun V hV => by
      have := arcsinCore_spec (mem_precisions hW hV) ((mem_precisions_le hW' hV).trans (by norm_num)) x₁ acos
      change CoreSpec _ (arcFn acos x) V
      unfold arcFn; exact this)
    (fun hz => by
      change 1 / 2 ^ (bits + 2) ≤ |arcFn acos x|
      unfold arcCall at hz
      unfold arcFn
      cases acos
      · simp only [Bool.false_eq_true, ite_false] at hz ⊢
        exact arcsin_gap (fun h => by simp [h] at hz) x₁ hd
      · simp only [ite_true] at hz ⊢
        exact arccos_gap (fun h => by simp [h] at hz) x₁ hd)
    (fun r h => by
      cases acos
      · simp only [arcCall, Bool.false_eq_true, ite_false] at h ⊢
        split_ifs at h with h₀; cases h; simp [arcFn, h₀]
      · simp only [arcCall, ite_true] at h ⊢
        split_ifs at h with h₀; cases h; simp [arcFn, h₀])
    (fun r h => by
      cases acos
      · simp only [arcCall, Bool.false_eq_true, ite_false] at h ⊢
        split_ifs at h with h₀; simp [arcFn, h₀]
      · simp only [arcCall, ite_true] at h ⊢
        split_ifs at h with h₀; simp [arcFn, h₀])
    hq (fun h => (hdbl h).1)
    (value := fun b => if acos then acosFpValue b size x rd else asinFpValue b size x rd)
    (bound := fun b => if acos then acosAttemptBound b size x rd else asinAttemptBound b size x rd)
    (pole := fun b => asinPole rd (rd.double b x))
    (fun h b j np _ => by
      change KernelResult _ _ (arcFn acos x)
      unfold arcFn
      cases acos
      · simpa using asin_result b size (hdbl h).2 x₁ np
      · simpa using acos_result b size (hdbl h).2 x₁ np)
    (fun h => (hdd h).1) (far := fun b _ => ddAsinFar b x ddRd)
    (fun h b full nf => ddArc_result b ddSize acos (hdd h).2.2 x₁ (hdd h).2.1 nf full)
    (more := fun b s => qu = true ∧ b.QuickAnswers o inRange lo hi qMargin qBound limit (b.quickArcParts acos (x : ℝ)) s)
    (fun narrow b s h => (hqu h.1).2.answer holds (fun _ => narrow) (hdd (hqu h.1).1).1 (quickArc_near b acos (hqu h.1).2.double x₁)
      (by rw [U_val]; norm_num) (by norm_num) h.2)
    hf (fun hi => holds hi) b₁ b₂

end Libq
