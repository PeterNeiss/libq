module

public import Libq.Fixed
public import Libq.OneInput

/-!
# sin and cos store the same result in every build

A call of `math::sin` or `math::cos` (radians) onto an output that the double tier takes and the double-double tier does
not (at most 36 bits for its largest value and its notch together): the tier's kernel, the integer path's precisions, and
no open hypothesis left. The deep step matters: next to a multiple of π the double tier decides results that the
precisions up to the cap cannot.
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

/-- **sin and cos store the same result in every build.**

For every output grid of a 64-bit notch, input `x` that the tier reads exactly or as an index on a 64-bit notch, and size
of the kernel: whatever the two builds fuse, however they round ties, whether the double tier runs or not, and whether the
result comes from a compile-time table. `fast` is the answer of the tiers before the integer path.

`Mag`, `E` and `W` are the core's magnitude bits, its limbs and the start precision (at least 16 in the code). -/
theorem trig_determinism (cosine : Bool) {o : Out} (ho : o.Small) (size : TrigSize) {inRange : Bool}
    (hr : inRange = true → o.first ≤ o.index (-1) ∧ o.index 1 ≤ o.last)
    {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {rd : Reading} (hrd : rd.Fits x)
    {Mag E W : ℕ} (hMag : 1 ≤ Mag) (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hE : 1 ≤ E) (hW : 16 ≤ W)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (trigCall cosine x Mag E W quick).tableEntry o n = some s)
      ∨ (b.fpDecide o (trigValue b size cosine x rd) (trigAttemptBound b size cosine x rd)).bind (o.finish inRange) = some s)
    (b₁ b₂ : Build) :
    (trigCall cosine x Mag E W quick).result o fast b₁ = (trigCall cosine x Mag E W quick).result o fast b₂ := by
  -- the kernel, in every build
  have kernel : ∀ b : Build, KernelResult (trigValue b size cosine x rd) (trigAttemptBound b size cosine x rd)
      (sin (x + turn cosine * (π / 2))) ∧ 2 ^ (-109 : ℤ) ≤ trigAttemptBound b size cosine x rd := fun b => by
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
  refine one_input ho (inRange := inRange) (value := fun b => trigValue b size cosine x rd)
    (bound := fun b => trigAttemptBound b size cosine x rd) (fun hi => ?_) (fun b => ?_) (fun r h => ?_)
    (fun s h j hj => ?_) (fun hz b j hj => ?_) hf b₁ b₂
  · rw [trigCall_y]
    exact ⟨(hr hi).1.trans (o.index_mono (neg_one_le_sin _)), (o.index_mono (sin_le_one _)).trans (hr hi).2⟩
  · rw [trigCall_y]; exact (kernel b).1
  · -- x = 0
    unfold trigCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀ h₁ <;> rw [Option.some.injEq] at h <;> simp [← h, h₀, h₁]
  · rw [trigCall_y]
    simp only [trigCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (holds V (mem_precisions hW hV)) hj
    exact hq V
  · -- no guess: the last precision goes past the tier's bound of 2^-109
    obtain ⟨V, hV, hV'⟩ := exists_deep W ((if cosine then 2 else 3) * (64 * E))
    have hV'' : 112 ≤ V := by split_ifs at hV' <;> omega
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := kernel b
    have small : ((trigCore Mag (turn cosine) x V).error = 20 ∨ (trigCore Mag (turn cosine) x V).error = 18)
        ∧ (trigCore Mag (turn cosine) x V).scale = (V + 10 : ℕ) := by
      unfold trigCore; dsimp only
      exact ⟨by split_ifs <;> simp, rfl⟩
    refine decide_of_fp b ho h₁ h₂ h₃ h₄ hj (holds V (by omega)) (by rcases small.1 with h | h <;> rw [h] <;> norm_num) ?_
    rw [small.2]
    have err : ((trigCore Mag (turn cosine) x V).error : ℝ) ≤ 20 := by
      rcases small.1 with h | h <;> rw [h] <;> norm_num
    have scale : (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ)) ≤ 2 ^ (-122 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-122 : ℤ) * 8192 = 2 ^ (-109 : ℤ) := by norm_num
    calc _ ≤ 2 * 20 * (2 : ℝ) ^ (-122 : ℤ) := by gcongr
      _ ≤ _ := by
        have p : (0 : ℝ) < 2 ^ (-122 : ℤ) := by positivity
        rw [← e] at h₅
        generalize (2 : ℝ) ^ (-122 : ℤ) = t at *
        linarith

end Libq
