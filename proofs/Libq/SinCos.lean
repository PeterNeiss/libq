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
  have tiny := tiny_η
  have M₁ := le_max_left 1 |x|
  have R₀ : 0 ≤ Red := le_trans (by positivity) s₃
  set M := max 1 |x| with hM
  have M₀ : 0 ≤ M := by linarith
  unfold Machine.ddTrigBound
  rw [← hM]
  have a₁ := prod_ge b 30 R₀ M₀
  have p₀ : 0 ≤ Abs + b.prod 30 Red M := by
    have big : η ≤ Red * M * (1 - U) := by
      have h₁ := η_le_200
      have h₂ : 3.02 / 2 ^ 106 * 1 ≤ Red * M := mul_le_mul s₃ M₁ zero_le_one R₀
      rw [hU]; norm_num at h₁ h₂ ⊢; linarith
    linarith
  have a₂ := rnd_ge b p₀
  have a₃ := b.rnd_nonneg p₀
  have a₄ := rnd_ge b (x := b.rnd (Abs + b.prod 30 Red M) + 1 / 2 ^ 500) (by positivity)
  generalize (1 : ℝ) / 2 ^ 500 = τ at *
  tri

theorem ddTrig_result (b : Build) (size : DdTrigSize) (cosine : Bool) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {rd : DdReading}
    (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddTrigValue b cosine x rd full) (ddTrigAttemptBound b size x rd full) (sin (x + turn cosine * (π / 2))) := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b hrd
  unfold ddTrigValue ddTrigAttemptBound
  dsimp only
  set X := b.ddRead (x : ℝ) rd
  have hU := U_val
  have X₁ : |X.hi| ≤ 2 ^ 20 + 1 := by
    have h₁ := r₁.hi_le
    have h₂ := abs_sub_abs_le_abs_sub X.val (x : ℝ)
    have h₃ : 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ 37.5 / 2 ^ 106 * 2 ^ 20 := by gcongr
    rw [hU] at h₁; norm_num at h₂ h₃ hx ⊢; linarith
  have M₁ := le_max_left 1 |X.hi|
  set M := max 1 |X.hi| with hM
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
  have bound : 0.999 * (size.Abs full + size.Red * M) + 990 * η ≤ b.ddTrigBound (size.Abs full) size.Red X.hi :=
    ddTrigBound_ge b A₀ s₃
  have total := ddInputBound_ge b rd (x := X.hi) (slope := 1) zero_le_one (bound := b.ddTrigBound (size.Abs full) size.Red X.hi)
    (by
      have h₁ := η_le_200
      have h₂ : 3.02 / 2 ^ 106 * 1 ≤ size.Red * M := mul_le_mul s₃ M₁ zero_le_one R₀
      norm_num at h₁ h₂ ⊢; linarith)
  rw [mul_one] at total
  refine ⟨k₁, by tri, ?_⟩
  have move : |sin (X.val + turn cosine * (π / 2)) - sin (x + turn cosine * (π / 2))| ≤ |X.val - x| := by
    convert abs_sin_sub_sin_le (X.val + turn cosine * (π / 2)) (x + turn cosine * (π / 2)) using 2; ring
  calc |v.val - sin (x + turn cosine * (π / 2))| = |(v.val - sin (X.val + turn cosine * (π / 2)))
        + (sin (X.val + turn cosine * (π / 2)) - sin (x + turn cosine * (π / 2)))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by tri

/-! ## Determinism -/

/-- **sin and cos store the same result in every build**, for |x| ≤ 2^20.

The double tier takes the call where `t.dbl` says so: then the output's notch is of 64 bits, and the tier reads the input
exactly or as an index on a 64-bit notch. The double-double tier takes it where `t.dd` does: then the notch has at most 256
bits, the indices at most 95, and `W` resolves the notch with 8 bits to spare (`start_bits`). Whatever the two builds fuse,
however they round ties, whichever tiers run, and whether the result comes from a compile-time table, they store the same.
On that tier the quick kernel goes first where `qu` says so: then x is a double, and `qBound` and `limit` are constants that
hold for its value as a pair and in parts. `t` has the tiers and what they read (`TierUse`). `inside` says that this tier
skips the range check, `inRange` that the double one does. `fast` is the answer of the tiers before the integer path.

`Mag`, `E` and `W` are the core's magnitude bits, its limbs and the start precision (at least 16 in the code). -/
theorem trig_determinism (cosine : Bool) {o : Out} {inRange : Bool}
    (hr : inRange = true → o.first ≤ o.index (-1) ∧ o.index 1 ≤ o.last) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20)
    {Mag E W : ℕ} (hMag : 1 ≤ Mag) (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hE : 1 ≤ E) (hW : 16 ≤ W)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    (t : TierUse o x W) (size : TrigSize) (ddSize : DdTrigSize)
    {inside : Bool} (hin : inside = true → o.Holds (trigCall cosine x Mag E W quick).y) {qu : Bool} {qMargin qBound limit : ℝ}
    (hqu : qu = true → t.dd = true ∧ QuickConsts o t.lo t.hi qMargin ∧ IsDouble (x : ℝ)
      ∧ 6e-20 + 3.1e-21 * max 1 |(x : ℝ)| ≤ qBound
      ∧ (o.Dyadic → limit ≤ 1 / 2 - 1.0002 * ((7.7e-20 + 3.1e-21 * max 1 |(x : ℝ)|) * o.factor) - 1.01 / 2 ^ 41))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (trigCall cosine x Mag E W quick).tableEntry o n = some s)
      ∨ (t.dbl = true ∧ (b.fpDecide o (trigValue b size cosine x t.rd) (trigAttemptBound b size cosine x t.rd)).bind
          (o.finish inRange) = some s)
      ∨ (t.dd = true ∧ ∃ full, b.ddAnswer o inside t.lo t.hi t.margin (ddTrigValue b cosine x t.ddRd full)
          (ddTrigAttemptBound b ddSize x t.ddRd full) = some s)
      ∨ (qu = true ∧ (b.ddAnswer o inside t.lo t.hi qMargin (b.quickPair o (b.pairOf (b.quickTrigParts cosine (x : ℝ)))) qBound = some s
        ∨ b.partsAnswer o inside limit (b.quickTrigParts cosine (x : ℝ)) = some s))) (b₁ b₂ : Build) :
    (trigCall cosine x Mag E W quick).result o fast b₁ = (trigCall cosine x Mag E W quick).result o fast b₂ := by
  have y := trigCall_y cosine x Mag E W quick
  have kernel : t.dbl = true → ∀ b, KernelResult (trigValue b size cosine x t.rd) (trigAttemptBound b size cosine x t.rd)
      (trigCall cosine x Mag E W quick).y ∧ 2 ^ (-109 : ℤ) ≤ trigAttemptBound b size cosine x t.rd := fun hb b => by
    obtain ⟨dx, near⟩ := reading_near b (t.hdbl hb).2
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := trig_bound b size.hS size.hC (turn cosine) (x := x) dx (by tri) size.hRel size.hAbsX
      (bound := trigAttemptBound b size cosine x t.rd) (by
        cases h : t.rd with
        | exact => exact .inl ⟨rfl, rfl⟩
        | index p q j => rw [h] at near; exact .inr ⟨near, rfl⟩)
    have := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ (-500 : ℤ)) h₂
    exact ⟨⟨h₁, h₂, h₃, by rw [y]; exact h₄.trans (by linarith)⟩, h₅⟩
  have holds : ∀ V, 16 ≤ V → (trigCore Mag (turn cosine) x V).Holds (trigCall cosine x Mag E W quick).y := fun V hV => by
    rw [y]; exact trigCore_holds hMag hV _ hx'
  refine one_input_quick t (inRange := inRange) (fun hi => ?_) (fun hb b => (kernel hb b).1)
    (fun hb b full => by rw [y]; exact ddTrig_result b ddSize cosine hx (t.hdd hb).2.1 full) (fun r h => ?_) (fun s h j hj => ?_)
    (fun _ => ?_) (inside := inside) hin (qu := qu) (v := fun b => b.quickTrigParts cosine (x : ℝ)) (qMargin := qMargin)
    (qBound := fun _ => qBound) (limit := fun _ => limit) (fun hb => ?_) hf b₁ b₂
  · rw [y]; exact ⟨(hr hi).1.trans (o.index_mono (neg_one_le_sin _)), (o.index_mono (sin_le_one _)).trans (hr hi).2⟩
  · unfold trigCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀ h₁ <;> rw [Option.some.injEq] at h <;> simp [← h, h₀, h₁]
  · simp only [trigCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (holds V (mem_precisions hW hV)) hj
    exact hq V
  · -- the last precision's interval is far below the double bound of 2^-109, and below what the other tier's margin leaves
    obtain ⟨V, hV, hV'⟩ := exists_deep W ((if cosine then 2 else 3) * (64 * E))
    have V₁ : W + 128 ≤ V := by split_ifs at hV' <;> omega
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, .inr ⟨holds V (by omega), ?_, fun hb b => ?_, fun hb => ?_⟩⟩
    all_goals
      have err : (trigCore Mag (turn cosine) x V).error = 20 ∨ (trigCore Mag (turn cosine) x V).error = 18 := quadrantQ_error _ _ _
    · rcases err with h | h <;> rw [h] <;> norm_num
    all_goals
      have err' : ((trigCore Mag (turn cosine) x V).error : ℝ) ≤ 20 := by rcases err with h | h <;> rw [h] <;> norm_num
      rw [show (trigCore Mag (turn cosine) x V).scale = ((V + 10 : ℕ) : ℤ) from rfl]
    · calc _ ≤ 2 * 20 * (2 : ℝ) ^ (-122 : ℤ) := by gcongr <;> [norm_num; omega]
        _ ≤ 0.05 * 2 ^ (-109 : ℤ) := by norm_num
        _ ≤ _ := by gcongr; exact (kernel hb b).2
    · have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
      calc _ ≤ 2 * 20 * (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ)) * o.factor := by gcongr
        _ ≤ 2 * 20 * 2 ^ (-147 : ℤ) := width_le (t.hdd hb).2.2 (by norm_num) (by omega)
        _ ≤ _ := by rw [U_val]; norm_num
  · obtain ⟨h₀, hc, dx, h₁, h₂⟩ := hqu hb
    refine ⟨h₀, hc, fun b => ?_⟩
    have u : ((turn cosine : ℤ) : ℝ) = if cosine then 1 else 0 := by cases cosine <;> simp [turn]
    have M := le_max_left 1 |(x : ℝ)|
    obtain ⟨-, -, l, close⟩ := quickTrig_err b cosine dx hx
    obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := quickTrigParts_err b cosine dx hx
    change |b.rnd ((b.quickTrigParts cosine (x : ℝ)).a * (b.quickTrigParts cosine (x : ℝ)).e + (b.quickTrigParts cosine (x : ℝ)).r)| ≤ _ at l
    have r := b.rnd_err ((b.quickTrigParts cosine (x : ℝ)).a * (b.quickTrigParts cosine (x : ℝ)).e + (b.quickTrigParts cosine (x : ℝ)).r)
    rw [← u, ← y] at k₅ close
    exact ⟨_, 7.7e-5, ⟨k₁, k₂, k₃, k₄.trans (by norm_num), by tri, k₅⟩, by tri, close.trans (by tri), h₂⟩

end Libq
