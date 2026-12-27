module

public import Libq.Fixed
public import Libq.Tiers
public import Libq.QuickTrig

/-!
# sin and cos store the same result in every build

A call of `math::sin` or `math::cos` (radians): the kernels of both tiers, the integer path's precisions, and no open
hypothesis left. The deep step matters: next to a multiple of π the double tier decides results that the precisions up
to the cap cannot.
-/

@[expose] public section

namespace Libq
open Real

/-- The polynomial sizes and the constants of `trig_k` at the output's target. -/
structure TrigSize where
  NS : ℕ
  NC : ℕ
  Rel : ℝ
  AbsX : ℝ
  hS : 3 ≤ NS ∧ NS ≤ 9
  hC : 3 ≤ NC ∧ NC ≤ 10
  hRel : ((trigRel NS NC : ℚ) : ℝ) ≤ 1.001 * Rel
  hAbsX : 1.2 * 2 ^ (-109 : ℤ) ≤ AbsX

/-- A quarter turn more for cos. -/
def turn (cosine : Bool) : ℤ := if cosine then 1 else 0

/-- `fp_attempt`: the kernel's value and its bound. -/
noncomputable def trigValue (b : Build) (size : TrigSize) (cosine : Bool) (x : ℚ) (rd : Reading) : ℝ :=
  b.trig size.NS size.NC (turn cosine) (rd.double b x)
noncomputable def trigAttemptBound (b : Build) (size : TrigSize) (cosine : Bool) (x : ℚ) (rd : Reading) : ℝ :=
  let bound := b.trigBound size.Rel size.AbsX (trigValue b size cosine x rd) (rd.double b x)
  match rd with
  | .exact => bound
  | .index _ _ _ => b.inputBound bound (rd.double b x)

/-- The call. A `trig_core` of `E` limbs has the deep extra `3·64·E` for sin and `2·64·E` for cos. -/
noncomputable def trigCall (cosine : Bool) (x : ℚ) (Mag E W : ℕ) (quick : ℕ → Quick) : Call where
  y := if cosine then cos x else sin x
  exact := if x = 0 then some (if cosine then 1 else 0) else none
  steps := steps (trigCore Mag (turn cosine) x) quick (precisions W ((if cosine then 2 else 3) * (64 * E)))

theorem trigCall_y (cosine : Bool) (x : ℚ) (Mag E W : ℕ) (quick : ℕ → Quick) :
    (trigCall cosine x Mag E W quick).y = sin (x + turn cosine * (π / 2)) := by
  cases cosine <;> simp [trigCall, turn, sin_add_pi_div_two]

/-! ## The double-double tier's part -/

/-- The constants of the double-double kernels' bounds, for the lean one (`false`) and the full one. -/
structure DdTrigSize where
  Abs : Bool → ℝ
  Red : ℝ
  hLean : 4.12e-22 ≤ Abs false
  hFull : 183 / 2 ^ 106 ≤ Abs true
  hRed : 3.02 / 2 ^ 106 ≤ Red

/-- `dd_attempt`: a kernel's value and its bound. -/
noncomputable def ddTrigValue (b : Build) (cosine : Bool) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ :=
  if full then b.fullTrig cosine (b.ddRead x rd) else b.leanTrig cosine (b.ddRead x rd)
noncomputable def ddTrigAttemptBound (b : Build) (size : DdTrigSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead x rd
  b.ddInputBound rd (b.ddTrigBound (size.Abs full) size.Red X.hi) X.hi 1

/-- The kernels' bound as the code rounds it. -/
theorem ddTrigBound_ge (b : Build) {Abs Red x : ℝ} (A₀ : 0 ≤ Abs) (s₃ : 3.02 / 2 ^ 106 ≤ Red) :
    0.999 * (Abs + Red * max 1 |x|) + 990 * η ≤ b.ddTrigBound Abs Red x := by
  have hU := U_val
  have hη := η_pos
  have tiny := tiny_η
  have M₁ := le_max_left 1 |x|
  have R₀ : 0 ≤ Red := le_trans (by positivity) s₃
  set M := max 1 |x| with hM
  have M₀ : 0 ≤ M := by linarith
  have RM : 0 ≤ Red * M := by positivity
  unfold Machine.ddTrigBound
  rw [← hM]
  have a₁ := prod_ge b 30 R₀ M₀
  have p₀ : 0 ≤ Abs + b.prod 30 Red M := by
    have : Red * M * (1 - U) - η ≤ b.prod 30 Red M := a₁
    have big : η ≤ Red * M * (1 - U) := by
      have h₁ := η_le_200
      have h₂ : 3.02 / 2 ^ 106 * 1 ≤ Red * M := mul_le_mul s₃ M₁ zero_le_one R₀
      rw [hU]; norm_num at h₁ h₂ ⊢; linarith
    linarith
  have a₂ := rnd_ge b p₀
  have a₃ := b.rnd_nonneg p₀
  have a₄ := rnd_ge b (x := b.rnd (Abs + b.prod 30 Red M) + 1 / 2 ^ 500) (by positivity)
  have t₀ : (0 : ℝ) ≤ 1 / 2 ^ 500 := by positivity
  generalize (1 : ℝ) / 2 ^ 500 = τ at *
  rw [hU] at *; linarith

theorem ddTrig_result (b : Build) (size : DdTrigSize) (cosine : Bool) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {rd : DdReading}
    (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddTrigValue b cosine x rd full) (ddTrigAttemptBound b size x rd full) (sin (x + turn cosine * (π / 2))) := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b hrd
  unfold ddTrigValue ddTrigAttemptBound
  dsimp only
  set X := b.ddRead (x : ℝ) rd
  have hU := U_val
  have hη := η_pos
  have tiny := tiny_η
  have X₁ : |X.hi| ≤ 2 ^ 20 + 1 := by
    have h₁ := r₁.hi_le
    have h₂ := abs_sub_abs_le_abs_sub X.val (x : ℝ)
    have h₃ : 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ 37.5 / 2 ^ 106 * 2 ^ 20 := by gcongr
    rw [hU] at h₁; norm_num at h₂ h₃ hx ⊢; linarith
  have M₁ := le_max_left 1 |X.hi|
  set M := max 1 |X.hi| with hM
  have M₀ : 0 ≤ M := by linarith
  obtain ⟨s₁, s₂, s₃⟩ := (⟨size.hLean, size.hFull, size.hRed⟩ : _ ∧ _ ∧ _)
  have R₀ : 0 ≤ size.Red := le_trans (by positivity) s₃
  have A₀ : 0 ≤ size.Abs full := by cases full <;> [exact le_trans (by norm_num) s₁; exact le_trans (by positivity) s₂]
  -- the kernel
  have kernel : (if full then b.fullTrig cosine X else b.leanTrig cosine X).Ok
      ∧ |(if full then b.fullTrig cosine X else b.leanTrig cosine X).val - sin (X.val + turn cosine * (π / 2))|
        ≤ size.Abs full + size.Red * M := by
    have t : ((turn cosine : ℤ) : ℝ) = if cosine then 1 else 0 := by cases cosine <;> simp [turn]
    have red : 3.02 / 2 ^ 106 * M ≤ size.Red * M := by gcongr
    rw [t]
    cases full
    · obtain ⟨k₁, k₂⟩ := leanTrig_err b cosine r₁ X₁
      exact ⟨k₁, k₂.trans (add_le_add s₁ red)⟩
    · obtain ⟨k₁, k₂⟩ := fullTrig_err b cosine r₁ X₁
      exact ⟨k₁, k₂.trans (add_le_add s₂ red)⟩
  obtain ⟨k₁, k₂⟩ := kernel
  set v := if full then b.fullTrig cosine X else b.leanTrig cosine X
  -- the bound as the code rounds it
  have RM : 0 ≤ size.Red * M := by positivity
  have bound : 0.999 * (size.Abs full + size.Red * M) + 990 * η ≤ b.ddTrigBound (size.Abs full) size.Red X.hi :=
    ddTrigBound_ge b A₀ s₃
  have total := ddInputBound_ge b rd (x := X.hi) (slope := 1) zero_le_one (bound := b.ddTrigBound (size.Abs full) size.Red X.hi)
    (by
      have h₁ := η_le_200
      have h₂ : 3.02 / 2 ^ 106 * 1 ≤ size.Red * M := mul_le_mul s₃ M₁ zero_le_one R₀
      norm_num at h₁ h₂ ⊢; linarith)
  have q₀ : 0 ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| := (abs_nonneg _).trans r₂
  rw [mul_one] at total
  refine ⟨k₁, by linarith, ?_⟩
  have move : |sin (X.val + turn cosine * (π / 2)) - sin (x + turn cosine * (π / 2))| ≤ |X.val - x| := by
    convert abs_sin_sub_sin_le (X.val + turn cosine * (π / 2)) (x + turn cosine * (π / 2)) using 2; ring
  calc |v.val - sin (x + turn cosine * (π / 2))| = |(v.val - sin (X.val + turn cosine * (π / 2)))
        + (sin (X.val + turn cosine * (π / 2)) - sin (x + turn cosine * (π / 2)))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-! ## Determinism -/

/-- **sin and cos store the same result in every build**, for |x| ≤ 2^20.

The double tier takes the call where `dbl` says so: then the output's notch is of 64 bits, and the tier reads the input
exactly or as an index on a 64-bit notch. The double-double tier takes it where `dd` does: then the notch has at most 256
bits, the indices at most 95, and `W` resolves the notch with 8 bits to spare (`start_bits`). Whatever the two builds fuse,
however they round ties, whichever tiers run, and whether the result comes from a compile-time table, they store the same.
On that tier the quick kernel takes the call where `qk` does, or its parts where `pk` does: then x is a double, and `qBound` or
`limit` a constant that holds for it. `inside` says that this tier skips the range check, `inRange` that the double one does.
`fast` is the answer of the tiers before the integer path.

`Mag`, `E` and `W` are the core's magnitude bits, its limbs and the start precision (at least 16 in the code). -/
theorem trig_determinism (cosine : Bool) {o : Out} {inRange : Bool}
    (hr : inRange = true → o.first ≤ o.index (-1) ∧ o.index 1 ≤ o.last) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20)
    {Mag E W : ℕ} (hMag : 1 ≤ Mag) (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hE : 1 ≤ E) (hW : 16 ≤ W)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : TrigSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x)
    {dd : Bool} (ddSize : DdTrigSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x ∧ o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {qk : Bool} {qMargin qBound : ℝ}
    (hqk : qk = true → dd = true ∧ QuickConsts o lo hi qMargin ∧ IsDouble (x : ℝ)
      ∧ 6e-20 + 3.1e-21 * max 1 |(x : ℝ)| ≤ qBound)
    {pk : Bool} {limit : ℝ} (hpk : pk = true → dd = true ∧ IsDouble (x : ℝ)
      ∧ limit ≤ 1 / 2 - 1.0002 * ((7.7e-20 + 3.1e-21 * max 1 |(x : ℝ)|) * o.factor) - 1.01 / 2 ^ 41)
    {inside : Bool} (hin : inside = true → o.Holds (trigCall cosine x Mag E W quick).y)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (trigCall cosine x Mag E W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (trigValue b size cosine x rd) (trigAttemptBound b size cosine x rd)).bind
          (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o inside lo hi margin (ddTrigValue b cosine x ddRd full)
          (ddTrigAttemptBound b ddSize x ddRd full) = some s)
      ∨ (qk = true ∧ b.ddAnswer o inside lo hi qMargin (b.quickPair o (b.quickTrig cosine (x : ℝ))) qBound = some s)
      ∨ (pk = true ∧ b.partsAnswer o inside limit (b.quickTrigParts cosine (x : ℝ)) = some s))
    (b₁ b₂ : Build) :
    (trigCall cosine x Mag E W quick).result o fast b₁ = (trigCall cosine x Mag E W quick).result o fast b₂ := by
  -- the double kernel, in every build
  have kernel : dbl = true → ∀ b : Build,
      KernelResult (trigValue b size cosine x rd) (trigAttemptBound b size cosine x rd) (sin (x + turn cosine * (π / 2)))
        ∧ 2 ^ (-109 : ℤ) ≤ trigAttemptBound b size cosine x rd := fun hb b => by
    obtain ⟨ho, hrd⟩ := hdbl hb
    have pack : ∀ {v bound y : ℝ}, IsDouble v ∧ 2 ^ (-500 : ℤ) ≤ bound ∧ U * |v| ≤ bound ∧ |v - y| ≤ 1.1 * bound
        ∧ 2 ^ (-109 : ℤ) ≤ bound → KernelResult v bound y ∧ 2 ^ (-109 : ℤ) ≤ bound := fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => by
      have := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ (-500 : ℤ)) h₂
      exact ⟨⟨h₁, h₂, h₃, by linarith⟩, h₅⟩
    refine pack ?_
    cases rd with
    | exact =>
      exact trig_bound b size.hS size.hC _ hrd (by linarith [show |(x : ℝ)| ≤ 2 ^ 20 from hx]) size.hRel
        size.hAbsX (.inl ⟨rfl, rfl⟩)
    | index p q j =>
      obtain ⟨p₀, q₀, -, q₁, e⟩ := hrd
      have near := inputDouble_err b p₀ q₀ q₁ j
      have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
      rw [← e'] at near
      have small : |b.inputDouble p q j| ≤ 2 ^ 20 + 1 := by
        have : |b.inputDouble p q j| ≤ |(x : ℝ)| + |b.inputDouble p q j - x| := by
          calc _ = |(x : ℝ) + (b.inputDouble p q j - x)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        linarith
      exact trig_bound b size.hS size.hC _ (b.rnd_double _) small size.hRel size.hAbsX (.inr ⟨near, rfl⟩)
  have holds : ∀ V, 16 ≤ V → (trigCore Mag (turn cosine) x V).Holds (sin (x + turn cosine * (π / 2))) :=
    fun V hV => trigCore_holds hMag hV _ hx'
  have shape : ∀ V, ((trigCore Mag (turn cosine) x V).error = 20 ∨ (trigCore Mag (turn cosine) x V).error = 18)
      ∧ (trigCore Mag (turn cosine) x V).scale = (V + 10 : ℕ) := fun V => by
    unfold trigCore; dsimp only
    exact ⟨quadrantQ_error _ _ _, rfl⟩
  -- the last precision
  obtain ⟨V, hV, hV'⟩ := exists_deep W ((if cosine then 2 else 3) * (64 * E))
  have hV'' : W + 128 ≤ V := by split_ifs at hV' <;> omega
  have err : ((trigCore Mag (turn cosine) x V).error : ℝ) ≤ 20 := by
    rcases (shape V).1 with h | h <;> rw [h] <;> norm_num
  have ne : (trigCore Mag (turn cosine) x V).error ≠ 2 ^ 64 - 1 := by rcases (shape V).1 with h | h <;> rw [h] <;> norm_num
  have holdsOut : inRange = true → o.Holds (trigCall cosine x Mag E W quick).y := fun hi => by
    rw [trigCall_y]
    exact ⟨(hr hi).1.trans (o.index_mono (neg_one_le_sin _)), (o.index_mono (sin_le_one _)).trans (hr hi).2⟩
  -- the last precision's interval is far below the part of a notch that the double-double tier's margin leaves
  have narrow : dd = true → (trigCall cosine x Mag E W quick).exact = none → (trigCall cosine x Mag E W quick).Narrow o := fun hb hz => by
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, .inr ⟨by rw [trigCall_y]; exact holds V (by omega), ne, ?_⟩⟩
    obtain ⟨-, -, hfac⟩ := hdd hb
    have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
    change 2 * ((trigCore Mag (turn cosine) x V).error : ℝ) * 2 ^ (-(trigCore Mag (turn cosine) x V).scale) * o.factor ≤ _
    rw [(shape V).2]
    calc _ ≤ 2 * 20 * (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
      _ = 40 * 2 ^ (-((V + 10 : ℕ) : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num)]; ring
      _ ≤ 40 * 2 ^ (-147 : ℤ) := by gcongr <;> [norm_num; omega]
      _ ≤ _ := by rw [U_val]; norm_num
  refine every_tier_and holdsOut (fun r h => ?_) (fun s h j hj => ?_) (dbl := dbl) (fun h => (hdbl h).1)
    (value := fun b => trigValue b size cosine x rd) (bound := fun b => trigAttemptBound b size cosine x rd)
    (pole := fun _ => False) (fun hb b j _ hj => ⟨?_, fun hz => .inl ?_⟩) (dd := false) (lo := lo) (hi := hi) (margin := margin)
    (by simp) (ddv := fun b => ddTrigValue b cosine x ddRd) (ddb := fun b => ddTrigAttemptBound b ddSize x ddRd)
    (far := fun _ _ => False) (by simp)
    (more := fun b s => (dd = true ∧ ∃ full, b.ddAnswer o inside lo hi margin (ddTrigValue b cosine x ddRd full)
          (ddTrigAttemptBound b ddSize x ddRd full) = some s)
      ∨ (qk = true ∧ b.ddAnswer o inside lo hi qMargin (b.quickPair o (b.quickTrig cosine (x : ℝ))) qBound = some s)
      ∨ (pk = true ∧ b.partsAnswer o inside limit (b.quickTrigParts cosine (x : ℝ)) = some s))
    (fun b s h => ?_) (fun b s h => ?_) b₁ b₂
  · -- x = 0
    unfold trigCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀ h₁ <;> rw [Option.some.injEq] at h <;> simp [← h, h₀, h₁]
  · rw [trigCall_y]
    simp only [trigCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (holds V (mem_precisions hW hV)) hj
    exact hq V
  · rw [trigCall_y]; exact (kernel hb b).1
  · -- no guess after the double tier: the last precision goes past its bound of 2^-109
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := kernel hb b
    refine decide_of_fp b (hdbl hb).1 h₁ h₂ h₃ h₄ hj (holds V (by omega)) ne ?_
    rw [(shape V).2]
    have scale : (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ)) ≤ 2 ^ (-122 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-122 : ℤ) * 8192 = 2 ^ (-109 : ℤ) := by norm_num
    calc _ ≤ 2 * 20 * (2 : ℝ) ^ (-122 : ℤ) := by gcongr
      _ ≤ _ := by
        have p : (0 : ℝ) < 2 ^ (-122 : ℤ) := by positivity
        rw [← e] at h₅
        generalize (2 : ℝ) ^ (-122 : ℤ) = t at *
        linarith
  · have t : ((turn cosine : ℤ) : ℝ) = if cosine then 1 else 0 := by cases cosine <;> simp [turn]
    have M := le_max_left 1 |(x : ℝ)|
    rcases h with ⟨h₀, full, hs⟩ | ⟨hb, hs⟩ | ⟨hb, hs⟩
    · -- the lean and the full kernel
      exact dd_answer hin (hdd h₀).1 (by rw [trigCall_y]; exact ddTrig_result b ddSize cosine hx (hdd h₀).2.1 full) (narrow h₀) hs
    · -- the quick one as a pair
      obtain ⟨h₀, hc, h₁, h₃⟩ := hqk hb
      obtain ⟨k₁, k₂, k₃, k₄⟩ := quickTrig_err b cosine h₁ hx
      refine quick_answer hin (narrow h₀) b hc (hdd h₀).1.lo_le (hdd h₀).1.hi_ge k₁ k₂ ?_ ?_ hs
      · have : 5 * U * |(b.quickTrig cosine (x : ℝ)).lo| ≤ 5 * U * 7.6e-5 := by have := U_pos; gcongr
        rw [U_val] at *; linarith
      rw [trigCall_y, t]; linarith
    · -- and in parts
      obtain ⟨h₀, h₁, h₃⟩ := hpk hb
      obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := quickTrigParts_err b cosine h₁ hx
      exact parts_answer hin (narrow h₀) b k₁ k₂ k₃ (k₄.trans (by norm_num)) (by rw [trigCall_y, t]; exact k₅) h₃ hs
  · rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, full, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨hb, id, h⟩)
    · exact .inr (.inr (.inr (.inl ⟨hb, full, h⟩)))
    · exact .inr (.inr (.inr (.inr h)))

end Libq
