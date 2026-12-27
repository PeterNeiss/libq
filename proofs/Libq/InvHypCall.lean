module

public import Libq.DDInvHypRes
public import Libq.QuickAHyp
public import Libq.Tiers

/-!
# asinh, acosh and atanh store the same result in every build

Calls of `math::asinh`, `acosh` and `atanh`, with the kernels of both tiers and the integer path: no open hypothesis.
The deep step adds the input's bits: a result is at least 2^-(bits + 2) from 0, or 0 exactly, and that precision
resolves it.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The calls -/

noncomputable def asinhCall (x : ℚ) (bits deep mag W : ℕ) (quick : ℕ → Quick) : Call where
  y := arsinh x
  exact := if x = 0 then some 0 else none
  steps := steps (asinhCore bits mag x) quick (precisions W deep)
noncomputable def acoshCall (x : ℚ) (bits deep mag W : ℕ) (quick : ℕ → Quick) : Call where
  y := arcosh x
  exact := if x = 1 then some 0 else none
  steps := steps (acoshCore bits mag x) quick (precisions W deep)
noncomputable def atanhCall (x : ℚ) (bits deep mag W : ℕ) (quick : ℕ → Quick) : Call where
  y := artanh x
  exact := if x = 0 then some 0 else none
  steps := steps (atanhCore bits mag x) quick (precisions W deep)

/-! ## The integer path's last step -/

theorem rat_far {x : ℚ} (h : x ≠ 0) {bits : ℕ} (hd : x.den ≤ 2 ^ bits) : 1 / 2 ^ bits ≤ |(x : ℝ)| := by
  have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have n := num_den x
  have n₁ : (1 : ℝ) ≤ (x.num.natAbs : ℕ) := by
    have : x.num.natAbs ≠ 0 := by simpa using h
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |(x : ℝ)| * x.den := by rw [← n]; exact n₁
    _ ≤ _ := by gcongr; exact_mod_cast hd

/-- A function's value at least 2^-(bits + 2) from 0, and the cores within one unit at 2^-(V + 4): the last precision
leaves an interval below the value and far below a notch. -/
theorem ahyp_last {o : Out} {run : ℕ → Approx} {y : ℝ} {W bits : ℕ} (hW : 16 ≤ W) (hb : bits ≤ 2048)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9)) (core : ∀ V ∈ precisions W bits, CoreSpec (run V) y V) (gap : y ≠ 0 → 1 / 2 ^ (bits + 2) ≤ |y|) :
    ∃ V ∈ precisions W bits, CoreSpec (run V) y V ∧ 2 * ((run V).error : ℝ) * 2 ^ (-(run V).scale) * o.factor ≤ 40 / 2 ^ 65
      ∧ (y ≠ 0 → 2 * ((run V).error : ℝ) * 2 ^ (-(run V).scale) < |y|) := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  obtain ⟨V, hV, h₁, h₂⟩ : ∃ V ∈ precisions W bits, 4 * W ≤ V ∧ W + bits ≤ V := by
    unfold precisions
    rw [min_eq_left (by omega : bits ≤ 2048)]
    split_ifs with h
    · exact ⟨W + bits, by simp, by omega, le_rfl⟩
    · exact ⟨4 * W, by simp, le_rfl, by omega⟩
  have c := core V hV
  refine ⟨V, hV, c, ?_, fun hy => ?_⟩
  · have w := c.width
    have e : (1 : ℝ) / 2 ^ (V + 4) * 2 ^ ((W : ℤ) - 9) ≤ 2 ^ (-61 : ℤ) := by
      rw [one_div, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    calc _ ≤ (1 : ℝ) / 2 ^ (V + 4) * 2 ^ ((W : ℤ) - 9) := mul_le_mul w hf' f₀.le (by positivity)
      _ ≤ 2 ^ (-61 : ℤ) := e
      _ ≤ _ := by norm_num
  · refine lt_of_le_of_lt c.width (lt_of_lt_of_le ?_ (gap hy))
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

/-- Where a double kernel's result decides, an interval that narrow decides too. -/
theorem decides_of_kernel (b : Build) {o : Out} (ho : o.Small) {v bound y : ℝ} (K : KernelResult v bound y) {j : ℤ}
    (hj : b.fpDecide o v bound = some j) {a : Approx} (hh : a.Holds y) (ne : a.error ≠ 2 ^ 64 - 1)
    (g₂ : 2 * (a.error : ℝ) * 2 ^ (-a.scale) * o.factor ≤ 40 / 2 ^ 65) (gap : 2 * (a.error : ℝ) * 2 ^ (-a.scale) < |y|) :
    (o.decide a).isSome := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  set g := 2 * (a.error : ℝ) * 2 ^ (-a.scale) with hg
  obtain ⟨k₁, k₂, k₃, k₄⟩ := K
  rcases le_total (1 / 4) (|y| * o.factor) with big | small
  · refine decide_of_fp b ho k₁ k₂ k₃ k₄ hj hh ne ?_
    have : |y| ≤ |v| + |v - y| := by
      calc |y| = |v - (v - y)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have : U * |y| ≤ 1.01 * bound := by
      have : U * |y| ≤ U * (|v| + 1.2 * bound) := by have := U_pos; gcongr; linarith
      have : 0 < bound := lt_of_lt_of_le (by positivity) k₂
      rw [U_val] at *; linarith
    refine le_of_mul_le_mul_right ?_ f₀
    have : U * (1 / 4) ≤ 1.01 * bound * o.factor := by
      calc U * (1 / 4) ≤ U * (|y| * o.factor) := by have := U_pos; gcongr
        _ = U * |y| * o.factor := by ring
        _ ≤ _ := by gcongr
    rw [U_val] at this
    norm_num at g₂ this; linarith
  · exact decide_near_zero hh ne (g₂.trans (by norm_num)) gap (small.trans (by norm_num))

/-! ## The values' distance from 0 -/

theorem log_one_add_ge {t : ℝ} (ht : 0 ≤ t) : min t 1 / 2 ≤ log (1 + t) := by
  have h := one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
  have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  rw [e] at h
  refine le_trans ?_ h
  rw [le_div_iff₀ (by linarith)]
  rcases le_total t 1 with h₁ | h₁
  · rw [min_eq_left h₁]; nlinarith
  · rw [min_eq_right h₁]; linarith

theorem pow_gap (bits : ℕ) : min ((1 : ℝ) / 2 ^ bits) 1 / 2 = 1 / 2 ^ (bits + 1) := by
  rw [min_eq_left (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)), pow_succ, div_div]

theorem gap_mono {bits : ℕ} {t : ℝ} (h : 1 / 2 ^ (bits + 1) ≤ t) : 1 / 2 ^ (bits + 2) ≤ t :=
  le_trans (by gcongr <;> norm_num) h

theorem arsinh_gap {x : ℚ} (h : x ≠ 0) {bits : ℕ} (hd : x.den ≤ 2 ^ bits) : 1 / 2 ^ (bits + 2) ≤ |arsinh x| := by
  have f := rat_far h hd
  have pos : ∀ t : ℝ, 1 / 2 ^ bits ≤ t → 1 / 2 ^ (bits + 1) ≤ arsinh t := fun t ht => by
    have t₀ : 0 ≤ t := le_trans (by positivity) ht
    have a : log (1 + t) ≤ arsinh t := by
      unfold arsinh
      have : 1 ≤ √(1 + t ^ 2) := one_le_sqrt.2 (by nlinarith)
      exact log_le_log (by linarith) (by linarith)
    have m : min (1 / 2 ^ bits) 1 ≤ min t 1 := min_le_min_right _ ht
    rw [← pow_gap]
    linarith [log_one_add_ge t₀]
  refine gap_mono ?_
  rcases le_total 0 (x : ℝ) with h₀ | h₀
  · rw [abs_of_nonneg h₀] at f
    rw [abs_of_nonneg (arsinh_nonneg_iff.2 h₀)]; exact pos _ f
  · rw [abs_of_nonpos h₀] at f
    rw [abs_of_nonpos (arsinh_nonpos_iff.2 h₀), ← arsinh_neg]; exact pos _ f

theorem arcosh_gap {x : ℚ} (x₁ : 1 ≤ x) (h : x ≠ 1) {bits : ℕ} (hd : x.den ≤ 2 ^ bits) : 1 / 2 ^ (bits + 2) ≤ |arcosh x| := by
  have x₁' : (1 : ℝ) ≤ x := by exact_mod_cast x₁
  have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have far : 1 / 2 ^ bits ≤ (x : ℝ) - 1 := by
    have e : ((x : ℝ) - 1) * x.den = ((x.num - x.den : ℤ) : ℝ) := by
      rw [Rat.cast_def x]; push_cast; field_simp
    have nz : x.num - x.den ≠ 0 := by
      intro hz
      exact h (by rw [← Rat.num_div_den x, show x.num = x.den by omega]; simp)
    have one : (1 : ℝ) ≤ |((x.num - x.den : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs nz
    rw [← e, abs_mul, abs_of_pos d₀, abs_of_nonneg (by linarith)] at one
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ ((x : ℝ) - 1) * x.den := one
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by linarith)
  have a : log x ≤ arcosh x := by
    unfold arcosh
    exact log_le_log (by linarith) (by linarith [sqrt_nonneg ((x : ℝ) ^ 2 - 1)])
  have l := log_one_add_ge (by linarith : 0 ≤ (x : ℝ) - 1)
  rw [show 1 + ((x : ℝ) - 1) = x by ring] at l
  have m : min (1 / 2 ^ bits) 1 ≤ min ((x : ℝ) - 1) 1 := min_le_min_right _ far
  refine gap_mono ?_
  rw [abs_of_nonneg (arcosh_nonneg x₁'), ← pow_gap]
  linarith

theorem artanh_gap {x : ℚ} (h : x ≠ 0) (hx : |(x : ℝ)| < 1) {bits : ℕ} (hd : x.den ≤ 2 ^ bits) : 1 / 2 ^ (bits + 2) ≤ |artanh x| := by
  have f := rat_far h hd
  have pos : ∀ t : ℝ, 1 / 2 ^ bits ≤ t → t < 1 → 1 / 2 ^ (bits + 2) ≤ artanh t := fun t ht t₁ => by
    have t₀ : 0 ≤ t := le_trans (by positivity) ht
    rw [artanh_eq_half_log ⟨by linarith, t₁.le⟩]
    have a : log (1 + t) ≤ log ((1 + t) / (1 - t)) :=
      log_le_log (by linarith) (by rw [le_div_iff₀ (by linarith)]; nlinarith)
    have l := log_one_add_ge t₀
    have m : min (1 / 2 ^ bits) 1 ≤ min t 1 := min_le_min_right _ ht
    have pg := pow_gap bits
    have e : (1 : ℝ) / 2 ^ (bits + 2) = 1 / 2 * (1 / 2 ^ (bits + 1)) := by rw [pow_succ]; ring
    rw [e]; linarith
  rcases le_total 0 (x : ℝ) with h₀ | h₀
  · rw [abs_of_nonneg h₀] at f hx
    rw [abs_of_nonneg (artanh_nonneg h₀)]; exact pos _ f hx
  · rw [abs_of_nonpos h₀] at f hx
    rw [abs_of_nonpos (artanh_nonpos h₀), ← artanh_neg']; exact pos _ f hx

/-! ## The frame -/

/-- **Determinism** of a function whose core is within its error at every precision and whose value is at least
2^-(bits + 2) from 0 where it is not exact; the tiers leave the calls where `pole` or `far` holds. -/
theorem ahyp_frame {c : Call} {o : Out} {run : ℕ → Approx} {W bits : ℕ} {quick : ℕ → Quick}
    (hs : c.steps = steps run quick (precisions W bits)) (hW : 16 ≤ W) (hb : bits ≤ 2048) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    (core : ∀ V ∈ precisions W bits, CoreSpec (run V) c.y V) (gap : c.exact = none → 1 / 2 ^ (bits + 2) ≤ |c.y|)
    (exact_eq : ∀ r, c.exact = some r → c.y = r) (exact_zero : ∀ r, c.exact = some r → c.y = 0)
    (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (ho : dbl = true → o.Small) {value bound : Build → ℝ} {pole : Build → Prop}
    (double : dbl = true → ∀ (b : Build) (j : ℤ), ¬pole b → b.fpDecide o (value b) (bound b) = some j →
      KernelResult (value b) (bound b) c.y)
    {dd : Bool} {lo hi margin : ℝ} (hd : dd = true → DdConsts o lo hi margin) {ddv : Build → Bool → DD ℝ}
    {ddb : Build → Bool → ℝ} {far : Build → Bool → Prop}
    (ddk : dd = true → ∀ b full, ¬far b full → DdResult (ddv b full) (ddb b full) c.y)
    {more : Build → Stored → Prop} (hm : c.Narrow o → ∀ b s, more b s → ∃ a : Attempt, a.Proved o c.y
      ∧ (c.exact = none → o.Resolves c.steps c.y) ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s)
    {fast : Build → Option Stored} {inRange : Bool}
    (hf : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬pole b ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, ¬far b full ∧ b.ddAnswer o inRange lo hi margin (ddv b full) (ddb b full) = some s)
      ∨ more b s)
    (hr : inRange = true → o.Holds c.y) (b₁ b₂ : Build) :
    c.result o fast b₁ = c.result o fast b₂ := by
  have nz : c.exact = none → c.y ≠ 0 := fun hz h => by
    have := gap hz; rw [h, abs_zero] at this; have : (0 : ℝ) < 1 / 2 ^ (bits + 2) := by positivity
    linarith
  obtain ⟨V, hV, cs, g₂, g₃⟩ := ahyp_last (run := run) (y := c.y) hW hb hf' core (fun hy => by
    by_cases hz : c.exact = none
    · exact gap hz
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hz
      exact absurd (exact_zero r hr) hy)
  have step : (⟨run V, (quick V).quick, (quick V).K, (quick V).Q, (quick V).shift, false⟩ : Step) ∈ c.steps := by
    rw [hs]; exact List.mem_map.2 ⟨V, hV, rfl⟩
  have narrow : c.Narrow o := ⟨_, step, rfl, .inr ⟨cs.holds, cs.error, g₂.trans (by rw [U_val]; norm_num)⟩⟩
  refine every_tier_and (inRange := inRange) hr exact_eq (fun s h j hj => ?_) ho (value := value) (bound := bound) (pole := pole)
    (fun hb b j np hj => ⟨double hb b j np hj, fun hz => .inl ⟨_, step, rfl,
      decides_of_kernel b (ho hb) (double hb b j np hj) hj cs.holds cs.error g₂ (g₃ (nz hz))⟩⟩) hd (ddv := ddv) (ddb := ddb)
    (far := far) (fun hb b full nf => ⟨ddk hb b full nf, fun _ => narrow⟩) (hm narrow) hf b₁ b₂
  rw [hs] at h
  simp only [steps, List.mem_map] at h
  obtain ⟨V', hV', rfl⟩ := h
  refine o.settle_sound ?_ (core V' hV').holds hj
  exact hq V'

/-! ## The three functions -/

theorem quickAHyp_size : 5.01 * U * 2.24e-5 + 1e-50 ≤ 1.4e-20 := by rw [U_val]; norm_num

/-- **asinh stores the same result in every build**, for `x` 0 or from 2^-256 to 2^64 in magnitude, and on the double tier
from 2^-64; `bits` bound the input (`input_bits`), `mag` its magnitude (`in_mag`) and `deep` its denominator
(`input_den_bits`), the deep step's bits. -/
theorem asinh_determinism {o : Out} {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 2 ^ 64)
    {bits deep mag W : ℕ} (hb : 1 ≤ bits) (hb' : 2 * bits + mag ≤ 2 ^ 12) (hm : |(x : ℝ)| ≤ 2 ^ mag) (hdb : deep ≤ bits)
    (hd : x.den ≤ 2 ^ deep)
    (hW : 16 ≤ W) (hW' : W ≤ 1024) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AHypSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 64 ≤ |(x : ℝ)|))
    {dd : Bool} (ddSize : DdAHypSize) {ddRd : DdReading} {lo hi margin : ℝ} (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x)
    {qu : Bool} {qMargin qBound limit : ℝ} (hqu : qu = true → dd = true ∧ QuickUse o x lo hi qMargin qBound limit 1.4e-20 5e-21)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (asinhCall x bits deep mag W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (asinhFpValue b size x rd) (asinhFpBound b size x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o false lo hi margin (ddAsinhValue b x ddRd full) (ddAsinhBound b ddSize x ddRd full) = some s)
      ∨ (qu = true ∧ b.QuickAnswers o false lo hi qMargin qBound limit (b.quickAsinhParts (x : ℝ)) s))
    (b₁ b₂ : Build) : (asinhCall x bits deep mag W quick).result o fast b₁ = (asinhCall x bits deep mag W quick).result o fast b₂ := by
  refine ahyp_frame (c := asinhCall x bits deep mag W quick) (inRange := false) rfl hW (by omega) hf'
    (fun V hV => asinhCore_spec hb hb' (mem_precisions hW hV) (mem_precisions_le hW' hV) hm)
    (fun hz => arsinh_gap (fun h => by simp [asinhCall, h] at hz) hd)
    (fun r h => by unfold asinhCall at h ⊢; split_ifs at h with h₀; cases h; simp [h₀])
    (fun r h => by unfold asinhCall at h ⊢; split_ifs at h with h₀; simp [h₀]) hq (fun h => (hdbl h).1)
    (pole := fun _ => False) (fun h b j _ _ => asinh_result b size (hdbl h).2.1 (hdbl h).2.2 x₁) (fun h => (hdd h).1)
    (far := fun _ _ => False) (fun h b full _ => ddAsinh_result b ddSize x₀ x₁ (hdd h).2 full)
    (more := fun b s => qu = true ∧ b.QuickAnswers o false lo hi qMargin qBound limit (b.quickAsinhParts (x : ℝ)) s) (fun narrow b s h =>
      (hqu h.1).2.answer (by simp) (fun _ => narrow) (hdd (hqu h.1).1).1 (quickAsinh_near b (hqu h.1).2.double (x₁.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) quickAHyp_size (by norm_num) h.2)
    (fun b s h => ?_) (by simp) b₁ b₂
  rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, full, h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨hb, id, h⟩)
  · exact .inr (.inr (.inl ⟨hb, full, id, h⟩))
  · exact .inr (.inr (.inr h))

/-- **acosh stores the same result in every build**, from 1 to 2^64. The tiers leave a call where what they read gives no
number, or an infinite bound (`acoshPole`, `ddAcoshFar`). -/
theorem acosh_determinism {o : Out} {x : ℚ} (x₀ : 1 ≤ x) (x₁ : (x : ℝ) ≤ 2 ^ 64)
    {bits deep mag W : ℕ} (hb : 1 ≤ bits) (hb' : 2 * bits + mag ≤ 2 ^ 12) (hm : (x : ℝ) ≤ 2 ^ mag) (hdb : deep ≤ bits)
    (hd : x.den ≤ 2 ^ deep)
    (hW : 16 ≤ W) (hW' : W ≤ 1024) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AHypSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x)
    {dd : Bool} (ddSize : DdAHypSize) {ddRd : DdReading} {lo hi margin : ℝ} (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x)
    {qu : Bool} {qMargin qBound limit : ℝ} (hqu : qu = true → dd = true ∧ QuickUse o x lo hi qMargin qBound limit 1.4e-20 5e-21)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (acoshCall x bits deep mag W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬acoshPole size.sharp rd (rd.double b x)
        ∧ (b.fpDecide o (acoshFpValue b size x rd) (acoshAttemptBound b size x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬ddAcoshFar b x ddRd
        ∧ b.ddAnswer o false lo hi margin (ddAcoshValue b x ddRd full) (ddAcoshBound b ddSize x ddRd full) = some s)
      ∨ (qu = true ∧ b.QuickAnswers o false lo hi qMargin qBound limit (b.quickAcoshParts (x : ℝ)) s))
    (b₁ b₂ : Build) : (acoshCall x bits deep mag W quick).result o fast b₁ = (acoshCall x bits deep mag W quick).result o fast b₂ := by
  have x₀' : (1 : ℝ) ≤ x := by exact_mod_cast x₀
  refine ahyp_frame (c := acoshCall x bits deep mag W quick) rfl hW (by omega) hf'
    (fun V hV => acoshCore_spec hb hb' (mem_precisions hW hV) (mem_precisions_le hW' hV) x₀ hm)
    (fun hz => arcosh_gap x₀ (fun h => by simp [acoshCall, h] at hz) hd)
    (fun r h => by unfold acoshCall at h ⊢; split_ifs at h with h₀; cases h; simp [h₀, arcosh_zero])
    (fun r h => by unfold acoshCall at h ⊢; split_ifs at h with h₀; simp [h₀, arcosh_zero]) hq (fun h => (hdbl h).1)
    (pole := fun b => acoshPole size.sharp rd (rd.double b x)) (fun h b j np _ => acosh_result b size (hdbl h).2 x₀' x₁ np)
    (fun h => (hdd h).1) (far := fun b _ => ddAcoshFar b x ddRd)
    (fun h b full nf => ddAcosh_result b ddSize x₀' x₁ (hdd h).2 nf full)
    (more := fun b s => qu = true ∧ b.QuickAnswers o false lo hi qMargin qBound limit (b.quickAcoshParts (x : ℝ)) s) (fun narrow b s h =>
      (hqu h.1).2.answer (by simp) (fun _ => narrow) (hdd (hqu h.1).1).1 (quickAcosh_near b (hqu h.1).2.double x₀' (x₁.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) quickAHyp_size (by norm_num) h.2)
    hf (by simp) b₁ b₂

/-- **atanh stores the same result in every build**, inside (−1, 1). An input that the double tier does not read exactly
needs a notch of at most 1 there (`near_pole_ok`); the tiers leave a call whose reading reaches ±1. -/
theorem atanh_determinism {o : Out} {x : ℚ} (x₀ : |x| < 1)
    {bits deep mag W : ℕ} (hb : 1 ≤ bits) (hb' : 2 * bits + mag ≤ 2 ^ 12) (hdb : deep ≤ bits) (hd : x.den ≤ 2 ^ deep)
    (hW : 16 ≤ W) (hW' : W ≤ 1024) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AHypSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x ∧ (rd = .exact ∨ o.p ≤ o.q))
    {dd : Bool} (ddSize : DdAHypSize) {ddRd : DdReading} {lo hi margin : ℝ} (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x)
    {qu : Bool} {qMargin qBound limit : ℝ} (hqu : qu = true → dd = true ∧ QuickUse o x lo hi qMargin qBound limit 1.4e-20 5e-21)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (atanhCall x bits deep mag W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬atanhPole (rd.double b x)
        ∧ (b.fpDecide o (atanhFpValue b size x rd) (atanhAttemptBound b size x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬ddAtanhFar b x ddRd
        ∧ b.ddAnswer o false lo hi margin (ddAtanhValue b x ddRd full) (ddAtanhAttemptBound b ddSize x ddRd full) = some s)
      ∨ (qu = true ∧ b.QuickAnswers o false lo hi qMargin qBound limit (b.quickAtanhParts (x : ℝ)) s))
    (b₁ b₂ : Build) : (atanhCall x bits deep mag W quick).result o fast b₁ = (atanhCall x bits deep mag W quick).result o fast b₂ := by
  have x₀' : |(x : ℝ)| < 1 := by rw [← Rat.cast_abs]; exact_mod_cast x₀
  refine ahyp_frame (c := atanhCall x bits deep mag W quick) rfl hW (by omega) hf'
    (fun V hV => atanhCore_spec hb hb' (mem_precisions hW hV) (mem_precisions_le hW' hV) x₀
      (hd.trans (Nat.pow_le_pow_right (by norm_num) hdb)))
    (fun hz => artanh_gap (fun h => by simp [atanhCall, h] at hz) x₀' hd)
    (fun r h => by unfold atanhCall at h ⊢; split_ifs at h with h₀; cases h; simp [h₀, artanh_zero])
    (fun r h => by unfold atanhCall at h ⊢; split_ifs at h with h₀; simp [h₀, artanh_zero]) hq (fun h => (hdbl h).1)
    (pole := fun b => atanhPole (rd.double b x))
    (fun h b j np hj => atanh_result b size (hdbl h).1 (hdbl h).2.1 x₀' (hdbl h).2.2 np hj)
    (fun h => (hdd h).1) (far := fun b _ => ddAtanhFar b x ddRd)
    (fun h b full nf => ddAtanh_result b ddSize x₀' (hdd h).2 nf full)
    (more := fun b s => qu = true ∧ b.QuickAnswers o false lo hi qMargin qBound limit (b.quickAtanhParts (x : ℝ)) s) (fun narrow b s h =>
      (hqu h.1).2.answer (by simp) (fun _ => narrow) (hdd (hqu h.1).1).1 (quickAtanh_near b (hqu h.1).2.double x₀') quickAHyp_size (by norm_num) h.2)
    hf (by simp) b₁ b₂

end Libq
