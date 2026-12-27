module

public import Libq.QuickLog
public import Libq.Tiers

/-!
# log stores the same result in every build

A call of `math::log`, with the kernels of both tiers and the integer path: no open hypothesis. There is no deep step: for
an input of 64 bits a result is at least 2^-65 from 0, or 0, and the cap's precision resolves that. Where the double-double
tier decides, the cap decides by that tier's margin alone.
-/

@[expose] public section

namespace Libq
open Real

/-- What `fp_attempt` adds with log's slope `1/|x|`. -/
def Machine.logSlopeBound {α : Type} [Field α] [LinearOrder α] (b : Machine α) (bound x : α) : α :=
  b.rnd (bound + b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) (b.rnd (1 / |x|)))

/-- **The kernel of log keeps its bound**, at the double `x'` read for the input `x`, between 2^-100 and 2^100. -/
theorem log_kernel (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {x x' : ℝ} (hx : IsDouble x') (l₀ : 1 / 2 ^ 100 ≤ x')
    (l₁ : x' ≤ 2 ^ 100) {Rel : ℝ} (hRel : ((logRel N : ℚ) : ℝ) ≤ 1.001 * Rel) {bound : ℝ}
    (hb : (x' = x ∧ bound = b.expBound Rel |b.logValue N x'|)
      ∨ (|x' - x| ≤ 1 / 2 ^ 50 * |x'| ∧ bound = b.logSlopeBound (b.expBound Rel |b.logValue N x'|) x')) :
    KernelResult (b.logValue N x') bound (log x) := by
  have x₀ : 0 < x' := lt_of_lt_of_le (by positivity) l₀
  have e := logValue_err b h₁ h₂ hx x₀
  have rU : 5 * U ≤ Rel := by
    have h : (5.01 * u : ℚ) ≤ logRel N := by
      obtain ⟨a, -, -⟩ := logRel_facts h₁ h₂
      have d := (atanhFit_facts h₁ h₂).2.1
      have z : (5.01 * u : ℚ) ≤ u + 2 * u / (1 - zLog) + 2 * u + 3 / 2 ^ 86 := by decide +kernel
      unfold logRel; linarith
    have h : ((5.01 * u : ℚ) : ℝ) ≤ ((logRel N : ℚ) : ℝ) := by exact_mod_cast h
    rw [Rat.cast_mul, u_cast] at h; push_cast at h
    have := U_pos; linarith
  have R₀ : 0 ≤ Rel := le_trans (by have := U_pos; positivity) rU
  have vd : IsDouble (b.logValue N x') := b.rnd_double _
  set v := b.logValue N x'
  have v₀ := abs_nonneg v
  obtain ⟨t₁, t₂⟩ := expBound_ge b R₀ v₀
  have Bd : IsDouble (b.expBound Rel |v|) := b.rnd_double _
  set B := b.expBound Rel |v|
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hη := η_pos
  have Rv : 1.17 * ((logRel N : ℚ) : ℝ) * |v| ≤ 1.1712 * (Rel * |v|) := by
    calc _ ≤ 1.17 * (1.001 * Rel) * |v| := by gcongr
      _ ≤ _ := by have : 0 ≤ Rel * |v| := by positivity
                  linarith
  have Uv : 5 * (U * |v|) ≤ Rel * |v| := by
    calc _ = 5 * U * |v| := by ring
      _ ≤ _ := by gcongr
  have Uv₀ : 0 ≤ U * |v| := mul_nonneg U_pos.le v₀
  have B₁ : U * |v| ≤ B := by linarith
  have B₂ : |v - log x'| ≤ 1.19 * B := by linarith
  rcases hb with ⟨rfl, rfl⟩ | ⟨hi, rfl⟩
  · exact ⟨vd, t₁, B₁, by linarith⟩
  · rw [abs_of_pos x₀] at hi
    unfold Machine.logSlopeBound
    rw [abs_of_pos x₀]
    -- the added term is 2^-50 up to roundings
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 150 := by
      have : (1 : ℝ) / 2 ^ 150 = 2 ^ (-150 : ℤ) := by rw [zpow_neg, one_div]; rfl
      rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨p₁, -⟩ := b.rnd_between (x := 1 / 2 ^ 50 * x') (n.trans (by
      calc (1 : ℝ) / 2 ^ 150 = 1 / 2 ^ 50 * (1 / 2 ^ 100) := by norm_num
        _ ≤ _ := by gcongr))
    obtain ⟨q₁, -⟩ := b.rnd_between (x := 1 / x') (n.trans (by
      calc (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 100 := by norm_num
        _ ≤ _ := by gcongr))
    have add : 1 / 2 ^ 50 * 0.999 ≤ b.rnd (1 / 2 ^ 50 * x') * b.rnd (1 / x') := by
      have u₁ : 0 ≤ 1 - U := by rw [U_val]; norm_num
      calc 1 / 2 ^ 50 * 0.999 ≤ 1 / 2 ^ 50 * ((1 - U) * (1 - U)) := by gcongr; rw [U_val]; norm_num
        _ = 1 / 2 ^ 50 * x' * (1 - U) * (1 / x' * (1 - U)) := by field_simp
        _ ≤ _ := by gcongr; exact b.rnd_nonneg (by positivity)
    have Q₁ := (abs_le.1 (b.prod_err 12 (b.rnd (1 / 2 ^ 50 * x')) (b.rnd (1 / x')))).1
    have a₀ : 0 ≤ b.rnd (1 / 2 ^ 50 * x') * b.rnd (1 / x') := le_trans (by positivity) add
    have Q₀ : 0 ≤ b.prod 12 (b.rnd (1 / 2 ^ 50 * x')) (b.rnd (1 / x')) := by
      unfold Machine.prod; split_ifs
      · exact a₀
      · exact b.rnd_nonneg a₀
    rw [abs_of_nonneg a₀] at Q₁
    generalize b.prod 12 (b.rnd (1 / 2 ^ 50 * x')) (b.rnd (1 / x')) = Q at *
    generalize b.rnd (1 / 2 ^ 50 * x') * b.rnd (1 / x') = P at *
    have mv : |log x' - log x| ≤ 1.0012 * (1 / 2 ^ 50) := by
      set δ := (x - x') / x' with hδ
      have d : |δ| ≤ 1 / 2 ^ 50 := by
        rw [hδ, abs_div, abs_of_pos x₀, div_le_iff₀ x₀, abs_sub_comm]; exact hi
      have xp : 0 < x := by
        have := (abs_le.1 hi).2
        have : 1 / 2 ^ 50 * x' ≤ 0.5 * x' := by gcongr; norm_num
        linarith
      have : log x' - log x = -log (1 + δ) := by
        rw [show 1 + δ = x / x' by rw [hδ]; field_simp; ring, log_div xp.ne' x₀.ne']; ring
      rw [this, abs_neg]
      refine (abs_log_le (d.trans (by norm_num))).trans ?_
      linarith
    have ge : B ≤ b.rnd (B + Q) := by
      calc B = b.rnd B := (b.rnd_eq Bd).symm
        _ ≤ _ := b.rnd_mono (by linarith)
    have s := (abs_le.1 (b.rnd_err (B + Q))).1
    rw [abs_of_nonneg (by linarith [(lt_of_lt_of_le (by positivity) t₁ : 0 < B)])] at s
    have small : η ≤ 1 / 2 ^ 50 * 0.0001 := by
      have : 1000000 * η ≤ U * U := Build.η_le_U
      rw [U_val] at this; norm_num at this ⊢; linarith
    refine ⟨vd, t₁.trans ge, B₁.trans ge, ?_⟩
    have tri : |v - log x| ≤ |v - log x'| + |log x' - log x| := by
      calc |v - log x| = |(v - log x') + (log x' - log x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have B₀ : 0 ≤ B := le_trans (by positivity) t₁
    generalize (1 : ℝ) / 2 ^ 50 = c at *
    rw [U_val] at *
    linarith

/-- ln of a fraction with a denominator below 2^64 is 0 or at least 2^-65 from 0. -/
theorem log_far {x : ℚ} (hx : 0 < x) (h1 : x ≠ 1) (hd : x.den < 2 ^ 64) : 1 / 2 ^ 65 ≤ |log x| := by
  have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have d₁ : (x.den : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd.le
  have x₀ : (0 : ℝ) < x := by exact_mod_cast hx
  have xn : (x : ℝ) * x.den = x.num := by rw [Rat.cast_def x]; field_simp
  have gap : ∀ n : ℤ, (x.num - x.den = n) → n ≠ 0 → 1 / 2 ^ 64 ≤ |(x : ℝ) - 1| := fun n hn h0 => by
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have e : (x : ℝ) - 1 = n / x.den := by
      rw [eq_div_iff d₀.ne', ← hn]; push_cast; rw [sub_mul, xn, one_mul]
    rw [e, abs_div, abs_of_pos d₀]; gcongr
  have far := gap _ rfl (fun h => h1 (by rw [← Rat.num_div_den x, show x.num = x.den by omega]; simp))
  rcases lt_or_gt_of_ne (show (x : ℝ) ≠ 1 by exact_mod_cast h1) with h | h
  · have := log_le_sub_one_of_pos x₀
    rw [abs_of_neg (by linarith)] at far
    rw [abs_of_neg (log_neg x₀ h)]
    have : (1 : ℝ) / 2 ^ 65 ≤ 1 / 2 ^ 64 := by norm_num
    linarith
  · have := one_sub_inv_le_log_of_pos x₀
    rw [abs_of_pos (by linarith)] at far
    rw [abs_of_pos (log_pos h)]
    refine le_trans ?_ this
    rcases le_total (x : ℝ) 2 with h2 | h2
    · have : 1 - (x : ℝ)⁻¹ = (x - 1) / x := by field_simp
      rw [this, le_div_iff₀ x₀]
      calc (1 : ℝ) / 2 ^ 65 * x ≤ 1 / 2 ^ 65 * 2 := by gcongr
        _ = 1 / 2 ^ 64 := by norm_num
        _ ≤ _ := far
    · have : (x : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
      have : (1 : ℝ) / 2 ^ 65 ≤ 1 / 2 := by norm_num
      linarith

/-- The size of `log_k` at the output's target, and its constant. -/
structure LogSize where
  N : ℕ
  Rel : ℝ
  h₁ : 2 ≤ N
  h₂ : N ≤ 9
  hRel : ((logRel N : ℚ) : ℝ) ≤ 1.001 * Rel

noncomputable def logAttemptBound (b : Build) (size : LogSize) (x : ℚ) (rd : Reading) : ℝ :=
  let v := b.logValue size.N (rd.double b x)
  match rd with
  | .exact => b.expBound size.Rel |v|
  | .index _ _ _ => b.logSlopeBound (b.expBound size.Rel |v|) (rd.double b x)

/-- The call, for an input of `bits` bits, which the deep step adds. -/
noncomputable def logCall (x : ℚ) (bits W : ℕ) (quick : ℕ → Quick) : Call where
  y := log x
  exact := if x = 1 then some 0 else none
  steps := steps (logCore bits x) quick (precisions W bits)

/-! ## The double-double tier's part -/

/-- The constants of the double-double kernels' bounds, for the lean one (`false`) and the full one. -/
structure DdLogSize where
  Abs : Bool → ℝ
  Per : Bool → ℝ
  hLean : 1.26e-7 * U ≤ Abs false ∧ 21 / 2 ^ 106 ≤ Per false
  hFull : 8.3 / 2 ^ 106 ≤ Abs true ∧ 11.3 / 2 ^ 106 ≤ Per true

noncomputable def ddLogValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ :=
  if full then b.fullLog (b.ddRead x rd) else b.leanLog (b.ddRead x rd)
noncomputable def ddLogAttemptBound (b : Build) (size : DdLogSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead x rd
  b.ddInputBound rd (b.ddLogBound (size.Abs full) (size.Per full) (ddLogValue b x rd full).hi) X.hi (b.rnd (1 / |X.hi|))

theorem DdLogSize.nonneg (size : DdLogSize) (full : Bool) : 8 / 2 ^ 106 ≤ size.Abs full ∧ 0 ≤ size.Per full := by
  obtain ⟨⟨s₁, s₂⟩, s₃, s₄⟩ := (⟨size.hLean, size.hFull⟩ : _ ∧ _)
  cases full
  · rw [U_val] at s₁; norm_num at s₁ ⊢; exact ⟨by linarith, le_trans (by positivity) s₂⟩
  · exact ⟨le_trans (by norm_num) s₃, le_trans (by positivity) s₄⟩

/-- The two kernels of log at any pair from 2^-100 to 2^100. -/
theorem ddLog_near (b : Build) (size : DdLogSize) {X : DD ℝ} (r₁ : X.Ok) (lo : 1 / 2 ^ 100 ≤ X.hi) (hi : X.hi ≤ 2 ^ 100)
    (full : Bool) : (if full then b.fullLog X else b.leanLog X).Ok
      ∧ |(if full then b.fullLog X else b.leanLog X).val - log X.val|
        ≤ size.Abs full + size.Per full * |(if full then b.fullLog X else b.leanLog X).hi| := by
  obtain ⟨⟨s₁, s₂⟩, s₃, s₄⟩ := (⟨size.hLean, size.hFull⟩ : _ ∧ _)
  cases full
  · obtain ⟨k₁, k₂⟩ := leanLog_err b r₁ lo hi
    exact ⟨k₁, k₂.trans (add_le_add s₁ (mul_le_mul_of_nonneg_right s₂ (abs_nonneg _)))⟩
  · obtain ⟨k₁, k₂⟩ := fullLog_err b r₁ lo hi
    exact ⟨k₁, k₂.trans (add_le_add s₃ (mul_le_mul_of_nonneg_right s₄ (abs_nonneg _)))⟩

theorem ddLog_result (b : Build) (size : DdLogSize) {x : ℚ} (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64)
    {rd : DdReading} (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddLogValue b x rd full) (ddLogAttemptBound b size x rd full) (log x) := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b hrd
  unfold ddLogAttemptBound
  dsimp only
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1 / 2 ^ 250 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; unfold η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have x₀ : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₃
  set X := b.ddRead (x : ℝ) rd with hX
  -- what is read, against x
  have rel : |X.val - x| ≤ 1e-30 * x := by
    refine r₃.trans ?_
    rw [abs_of_pos x₀]; gcongr; norm_num
  obtain ⟨v₁, v₂⟩ := abs_le.1 rel
  have Xv : 0 < X.val := by linarith
  have Xh := r₁.hi_near
  rw [abs_of_pos Xv, hU] at Xh
  obtain ⟨w₁, w₂⟩ := abs_le.1 Xh
  have X₁ : 0.999 * x ≤ X.hi := by linarith
  have X₂ : X.hi ≤ 1.001 * x := by linarith
  have X₀ : 0 < X.hi := by linarith
  have Xa : |X.hi| = X.hi := abs_of_pos X₀
  have lo : 1 / 2 ^ 100 ≤ X.hi := le_trans (by norm_num) ((mul_le_mul_of_nonneg_left x₃ (by norm_num)).trans X₁)
  have hi : X.hi ≤ 2 ^ 100 := X₂.trans ((mul_le_mul_of_nonneg_left x₄ (by norm_num)).trans (by norm_num))
  obtain ⟨A₀, P₀⟩ := size.nonneg full
  obtain ⟨k₁, k₂⟩ := ddLog_near b size r₁ lo hi full
  change (ddLogValue b x rd full).Ok at k₁
  change |(ddLogValue b x rd full).val - _| ≤ _ + _ * |(ddLogValue b x rd full).hi| at k₂
  set v := ddLogValue b x rd full
  have Pv : 0 ≤ size.Per full * |v.hi| := mul_nonneg P₀ (abs_nonneg _)
  have base : 0.999 * (size.Abs full + size.Per full * |v.hi|) ≤ b.ddLogBound (size.Abs full) (size.Per full) v.hi := by
    unfold Machine.ddLogBound
    have a₁ := prod_ge b 41 P₀ (abs_nonneg v.hi)
    have h₁ : 1000000 * η ≤ 8 / 2 ^ 106 := by norm_num at ηs ⊢; linarith
    have p₀ : 0 ≤ size.Abs full + b.prod 41 (size.Per full) |v.hi| := by rw [hU] at a₁; linarith
    have a₂ := rnd_ge b p₀
    rw [hU] at *; linarith
  -- the slope
  have iX : |1 / (|X.hi|)| = 1 / X.hi := by rw [Xa, abs_of_pos (by positivity)]
  have s₅ := b.rnd_err_normal (x := 1 / |X.hi|) (by
    rw [iX, le_div_iff₀ X₀]
    calc (2 : ℝ) ^ (-1022 : ℤ) * X.hi ≤ 2 ^ (-1022 : ℤ) * 2 ^ 100 := by gcongr
      _ = 2 ^ (-922 : ℤ) := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
  rw [iX, Xa, hU] at s₅
  rw [Xa]
  have iX₀ : 0 < 1 / X.hi := by positivity
  obtain ⟨s₆, s₇⟩ := abs_le.1 s₅
  set s := b.rnd (1 / X.hi)
  have sP : 0 ≤ s := by linarith
  have sT : s ≤ 2 ^ 101 := by
    have : 1 / X.hi ≤ 2 ^ 100 := by rw [div_le_iff₀ X₀]; rw [div_le_iff₀ (by positivity)] at lo; linarith
    have two : (2 : ℝ) ^ 101 = 2 * 2 ^ 100 := by norm_num
    linarith
  have total := ddInputBound_ge b rd (x := X.hi) (slope := s) sP
    (bound := b.ddLogBound (size.Abs full) (size.Per full) v.hi) (by
      have : 500 * η * (1 + s) ≤ 500 * (1 / 2 ^ 250) * (1 + 2 ^ 101) := by gcongr
      refine this.trans (le_trans ?_ base)
      norm_num at A₀ ⊢; linarith)
  set ρ := ((rd.rel : ℚ) : ℝ) * |X.hi| with hρ
  have q₀ : 0 ≤ ρ := (abs_nonneg _).trans r₂
  have ρs : 0 ≤ ρ * s := by positivity
  refine ⟨k₁, by linarith, ?_⟩
  -- the input's error, relative to x
  have move : |log X.val - log x| ≤ 1.01 * (ρ * s) := by
    have e : log X.val - log x = log (1 + (X.val - x) / x) := by
      rw [← log_div Xv.ne' x₀.ne']; congr 1; field_simp; ring
    have d : |(X.val - x) / x| ≤ 1.002 * (ρ * s) := by
      rw [abs_div, abs_of_pos x₀, div_le_iff₀ x₀]
      refine r₂.trans ?_
      have : 1 ≤ 1.002 * s * x := by
        have h₁ : 0.9999 * (1 / X.hi) ≤ s := by linarith
        have h₂ : 0.9999 / 1.001 ≤ s * x := by
          calc 0.9999 / 1.001 ≤ 0.9999 * (1 / X.hi) * x := by
                rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) X₀]; linarith
            _ ≤ _ := by gcongr
        norm_num at h₂; linarith
      calc ρ = ρ * 1 := (mul_one _).symm
        _ ≤ ρ * (1.002 * s * x) := by gcongr
        _ = _ := by ring
    have small : |(X.val - x) / x| ≤ 1 / 1000 := by
      rw [abs_div, abs_of_pos x₀, div_le_iff₀ x₀]; linarith
    rw [e]
    have := abs_log_le small
    linarith
  calc |v.val - log x| = |(v.val - log X.val) + (log X.val - log x)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **log stores the same result in every build**, for every input from 2^-64 to 2^64, where the start precision `W`
resolves the notch with 8 bits to spare (`start_bits`), on the tiers as in `trig_determinism`: `dbl` for the double one,
where the input's denominator has 64 bits, and `dd` for the double-double one; there a double x goes to the quick kernel
first, as a pair where `qk` holds, and in parts where `pk` does. -/
theorem log_determinism {o : Out} {x : ℚ} (hx : 0 < x) {bits W : ℕ} (hb : 1 ≤ bits) (hb' : bits ≤ 1024)
    (x₁ : 2 ^ (-(bits : ℤ)) ≤ (x : ℝ)) (x₂ : (x : ℝ) ≤ 2 ^ (bits : ℤ)) (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64)
    (hW : 16 ≤ W) (hW' : W ≤ 1024) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : LogSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x ∧ x.den < 2 ^ 64)
    {dd : Bool} (ddSize : DdLogSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x)
    {qk : Bool} {qMargin qBound : ℝ} (hqk : qk = true → dd = true ∧ QuickConsts o lo hi qMargin ∧ IsDouble (x : ℝ) ∧ 1.3e-20 ≤ qBound)
    {pk : Bool} {limit : ℝ} (hpk : pk = true → dd = true ∧ IsDouble (x : ℝ)
      ∧ limit ≤ 1 / 2 - 1.0002 * (2.6e-21 * o.factor) - 1.01 / 2 ^ 41)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (logCall x bits W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (b.logValue size.N (rd.double b x)) (logAttemptBound b size x rd)).bind
          (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o false lo hi margin (ddLogValue b x ddRd full)
          (ddLogAttemptBound b ddSize x ddRd full) = some s)
      ∨ (qk = true ∧ b.ddAnswer o false lo hi qMargin (b.quickPair o (b.quickLog (x : ℝ))) qBound = some s)
      ∨ (pk = true ∧ b.partsAnswer o false limit (b.quickLogParts (x : ℝ)) = some s))
    (b₁ b₂ : Build) :
    (logCall x bits W quick).result o fast b₁ = (logCall x bits W quick).result o fast b₂ := by
  have x₀ : (0 : ℝ) < x := by exact_mod_cast hx
  have kernel : dbl = true → ∀ b : Build,
      KernelResult (b.logValue size.N (rd.double b x)) (logAttemptBound b size x rd) (log x) := fun hb b => by
    obtain ⟨-, hrd, -⟩ := hdbl hb
    have lo : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 65 := by norm_num
    have hi : (2 : ℝ) ^ 65 ≤ 2 ^ 100 := by norm_num
    have le₁ : (1 : ℝ) / 2 ^ 65 ≤ 1 / 2 ^ 64 := by norm_num
    cases rd with
    | exact =>
      refine log_kernel b size.h₁ size.h₂ hrd ?_ ?_ size.hRel (.inl ⟨rfl, rfl⟩)
      · exact lo.trans (le₁.trans x₃)
      · exact le_trans x₄ (by norm_num)
    | index p q j =>
      obtain ⟨p₀, q₀, -, q₁, e⟩ := hrd
      have near := inputDouble_err b p₀ q₀ q₁ j
      have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
      rw [← e'] at near
      have c : (1 : ℝ) / 2 ^ 50 ≤ 0.001 := by norm_num
      have near' : |b.inputDouble p q j - x| ≤ 0.001 * |b.inputDouble p q j| := near.trans (by gcongr)
      have pos : 0 < b.inputDouble p q j := by
        by_contra hc
        push Not at hc
        rw [abs_of_nonpos hc] at near'
        linarith [(abs_le.1 near').1]
      rw [abs_of_pos pos] at near'
      obtain ⟨n₁, n₂⟩ := abs_le.1 near'
      refine log_kernel b size.h₁ size.h₂ (b.rnd_double _) ?_ ?_ size.hRel (.inr ⟨near, rfl⟩)
      · refine lo.trans ?_
        change _ ≤ b.inputDouble p q j
        have : (1 : ℝ) / 2 ^ 64 = 2 * (1 / 2 ^ 65) := by norm_num
        linarith
      · refine le_trans ?_ hi
        change b.inputDouble p q j ≤ _
        have : (2 : ℝ) ^ 65 = 2 * 2 ^ 64 := by norm_num
        linarith
  have size₁ : bits.size ≤ 11 := Nat.size_le.2 (by omega)
  have size₀ : bits < 2 ^ bits.size := Nat.lt_size_self bits
  have holds : ∀ V, 16 ≤ V → V ≤ 4096 → (logCore bits x V).Holds (log x) := fun V h h' =>
    logCore_holds h (by omega) hx
  have top : ∀ V ∈ precisions W bits, V ≤ 4096 := fun V h => mem_precisions_le hW' h
  have hh := holds (4 * W) (by omega) (by omega)
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  -- the cap: its error is 16 and the exponent, against the bits that the core adds for it
  set a := logCore bits x (4 * W) with ha
  have sc : a.scale = ((4 * W + 8 + bits.size : ℕ) : ℤ) := rfl
  have er : a.error ≤ 17 + bits := logExact_error hx x₁ x₂ _
  have er₀ : 1 ≤ a.error := by rw [ha]; unfold logCore logExact; dsimp only; omega
  have δ : 2 * (a.error : ℝ) * 2 ^ (-a.scale) ≤ 40 * 2 ^ (-((4 * W + 8 : ℕ) : ℤ)) := by
    have : 2 * a.error ≤ 40 * 2 ^ bits.size := by omega
    have : 2 * (a.error : ℝ) ≤ 40 * 2 ^ bits.size := by exact_mod_cast this
    have split : (2 : ℝ) ^ (-a.scale) * 2 ^ bits.size = 2 ^ (-((4 * W + 8 : ℕ) : ℤ)) := by
      rw [sc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    calc _ ≤ 40 * 2 ^ bits.size * (2 : ℝ) ^ (-a.scale) := by gcongr
      _ = _ := by rw [← split]; ring
  set g := 2 * (a.error : ℝ) * 2 ^ (-a.scale) with hg
  have g₁ : g ≤ 1 / 2 ^ 66 := by
    calc g ≤ 40 * 2 ^ (-((4 * W + 8 : ℕ) : ℤ)) := δ
      _ ≤ 40 * 2 ^ (-72 : ℤ) := by gcongr <;> [norm_num; omega]
      _ ≤ _ := by norm_num
  have g₂ : g * o.factor ≤ 40 / 2 ^ 65 := by
    calc g * o.factor ≤ 40 * 2 ^ (-((4 * W + 8 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
      _ = 40 * 2 ^ (-((4 * W + 8 : ℕ) : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num)]; ring
      _ ≤ 40 * 2 ^ (-65 : ℤ) := by gcongr <;> [norm_num; omega]
      _ ≤ _ := by norm_num
  have ne : a.error ≠ 2 ^ 64 - 1 := by omega
  have capStep : (⟨a, (quick (4 * W)).quick, (quick (4 * W)).K, (quick (4 * W)).Q, (quick (4 * W)).shift, false⟩ : Step)
      ∈ (logCall x bits W quick).steps := List.mem_map.2 ⟨4 * W, by unfold precisions; simp, rfl⟩
  -- after the double-double tier the cap decides
  have narrow : (logCall x bits W quick).Narrow o := by
    refine ⟨_, capStep, rfl, .inr ⟨hh, ne, ?_⟩⟩
    refine (le_of_eq ?_).trans (g₂.trans (by rw [U_val]; norm_num))
    rw [hg]
  refine one_input (inRange := false) (by simp) (dbl := dbl) (fun h => (hdbl h).1)
    (value := fun b => b.logValue size.N (rd.double b x)) (bound := fun b => logAttemptBound b size x rd) kernel
    (dd := dd) (lo := lo) (hi := hi) (margin := margin) (fun h => (hdd h).1)
    (ddv := fun b => ddLogValue b x ddRd) (ddb := fun b => ddLogAttemptBound b ddSize x ddRd)
    (fun hb b full => ddLog_result b ddSize x₃ x₄ (hdd hb).2 full) (fun r h => ?_) (fun s h j hj => ?_)
    (fun hb hz b j hj => ?_) (fun _ _ => narrow)
    (more := fun b s => (qk = true ∧ b.ddAnswer o false lo hi qMargin (b.quickPair o (b.quickLog (x : ℝ))) qBound = some s)
      ∨ (pk = true ∧ b.partsAnswer o false limit (b.quickLogParts (x : ℝ)) = some s)) (fun b s h => ?_) hf b₁ b₂
  · unfold logCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀
    rw [Option.some.injEq] at h; simp [← h, h₀]
  · simp only [logCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (holds V (mem_precisions hW hV) (top V hV)) hj
    exact hq V
  · -- the cap's precision decides after the double tier
    obtain ⟨ho, -, hd⟩ := hdbl hb
    have h1 : x ≠ 1 := fun h => by simp [logCall, h] at hz
    refine ⟨_, capStep, rfl, ?_⟩
    obtain ⟨k₁, k₂, k₃, k₄⟩ := kernel hb b
    have far := log_far hx h1 hd
    rcases le_total (1 / 4) (|log x| * o.factor) with big | small
    · -- away from 0 the kernel's bound is far wider than the error
      refine decide_of_fp b ho k₁ k₂ k₃ k₄ hj hh ne ?_
      rw [← hg]
      set B := logAttemptBound b size x rd
      set v := b.logValue size.N (rd.double b x)
      have : |log x| ≤ |v| + |v - log x| := by
        calc |log x| = |v - (v - log x)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have : U * |log x| ≤ 1.01 * B := by
        have : U * |log x| ≤ U * (|v| + 1.2 * B) := by have := U_pos; gcongr; linarith
        have : 0 < B := lt_of_lt_of_le (by positivity) k₂
        rw [U_val] at *; linarith
      refine le_of_mul_le_mul_right ?_ f₀
      have : U * (1 / 4) ≤ 1.01 * B * o.factor := by
        calc U * (1 / 4) ≤ U * (|log x| * o.factor) := by have := U_pos; gcongr
          _ = U * |log x| * o.factor := by ring
          _ ≤ _ := by gcongr
      rw [U_val] at this
      norm_num at g₂ this ⊢; linarith
    · -- near 0 both ends of the interval keep the value's sign, and stay within a notch of 0
      obtain ⟨l₁, l₂⟩ := hh.le
      have both : ∀ n : ℤ, |(n : ℝ) * 2 ^ (-a.scale) - log x| ≤ g →
          o.exactIndex n a.scale = round o.mode (o.index (log x)) := fun n h => by
        rw [o.exactIndex_eq, o.index_eq, o.index_eq]
        set y' := (n : ℝ) * 2 ^ (-a.scale)
        have d : |y' * o.factor - log x * o.factor| ≤ 40 / 2 ^ 65 := by
          rw [← sub_mul, abs_mul, abs_of_pos f₀]
          exact (mul_le_mul_of_nonneg_right h f₀.le).trans g₂
        have s : |log x * o.factor| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos f₀]; exact small
        have c : (40 : ℝ) / 2 ^ 65 ≤ 0.001 := by norm_num
        have b₁ := abs_le.1 s; have b₂ := abs_le.1 (d.trans c)
        by_cases hm : o.mode.isNearest = true
        · rw [round_near hm (j := 0) (by rw [abs_lt]; push_cast; constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]),
            round_near hm (j := 0) (by rw [abs_lt]; push_cast; constructor <;> linarith [b₁.1, b₁.2])]
        · have hm' : o.mode.isNearest = false := by simpa using hm
          have gap : g < |log x| := lt_of_le_of_lt g₁ (lt_of_lt_of_le (by norm_num) far)
          have h' := abs_le.1 h
          rcases le_total 0 (log x) with hp | hp
          · rw [abs_of_nonneg hp] at gap far
            have p₁ : 0 < y' := by linarith [h'.1]
            have p₂ : 0 < log x := by linarith [(by positivity : (0 : ℝ) < 1 / 2 ^ 65)]
            rw [round_inside hm' (j := 0) (by push_cast; positivity) (by push_cast; linarith [b₁.2, b₂.2]),
              round_inside hm' (j := 0) (by push_cast; positivity) (by push_cast; linarith [b₁.2])]
          · rw [abs_of_nonpos hp] at gap far
            have p₁ : y' * o.factor < 0 := mul_neg_of_neg_of_pos (by linarith [h'.2]) f₀
            have p₂ : log x * o.factor < 0 :=
              mul_neg_of_neg_of_pos (by linarith [(by positivity : (0 : ℝ) < 1 / 2 ^ 65)]) f₀
            rw [round_inside hm' (j := -1) (by push_cast; linarith [b₁.1, b₂.1]) (by push_cast; linarith),
              round_inside hm' (j := -1) (by push_cast; linarith [b₁.1]) (by push_cast; linarith)]
      have lo := both (a.value - a.error) (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
      have hi := both (a.value + a.error) (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
      change (o.decide a).isSome
      unfold Out.decide
      rw [lo, hi]
      split_ifs <;> simp_all
  · -- the quick kernel
    have near₀ : 1 / 2 ^ 1000 ≤ (x : ℝ) := le_trans (by gcongr <;> norm_num) x₃
    have near₁ : (x : ℝ) ≤ 2 ^ 1000 := x₄.trans (by gcongr <;> norm_num)
    rcases h with ⟨hb, hs⟩ | ⟨hb, hs⟩
    · obtain ⟨h₀, hc, h₁, h₃⟩ := hqk hb
      obtain ⟨k₁, k₂, k₃, k₄⟩ := quickLog_err b h₁ near₀ near₁
      refine quick_answer (c := logCall x bits W quick) (inRange := false) (by simp) (fun _ => narrow) b hc (hdd h₀).1.lo_le
        (hdd h₀).1.hi_ge k₁ k₂ ?_ ?_ hs
      · have : 5 * U * |(b.quickLog (x : ℝ)).lo| ≤ 5 * U * 2.25e-5 := by have := U_pos; gcongr
        rw [U_val] at *; linarith
      · change |(b.quickLog (x : ℝ)).val - log x| ≤ _; linarith
    · obtain ⟨h₀, h₁, h₃⟩ := hpk hb
      obtain ⟨k₁, k₂, k₃, k₄, -, k₅⟩ := quickLogParts_err b h₁ near₀ near₁
      exact parts_answer (c := logCall x bits W quick) (inRange := false) (by simp) (fun _ => narrow) b k₁ k₂ k₃ (k₄.trans (by norm_num)) k₅ h₃ hs

end Libq
