module

public import Libq.Exp

/-!
# exp stores the same result in every build

A call of `math::exp` onto an output that the double tier takes and the double-double tier does not: no open hypothesis.
-/

@[expose] public section

namespace Libq
open Real

/-- `deep_scaled`: the bits past the start that a result near `2^(-milli/1000·|x|)`, `|x| < 2^Mag`, may need. -/
def deepScaled (Mag milli : ℕ) : ℕ := if 20 ≤ Mag then 2048 else (2 ^ Mag * milli + 999) / 1000

/-- The size of `exp_k` at the output's target, and its constant. -/
structure ExpSize where
  N : ℕ
  Rel : ℝ
  h₁ : 4 ≤ N
  h₂ : N ≤ 13
  hRel : ((expRel N : ℚ) : ℝ) ≤ 1.001 * Rel

noncomputable def expAttemptBound (b : Build) (size : ExpSize) (x : ℚ) (rd : Reading) : ℝ :=
  let v := b.expValue size.N (rd.double b x)
  match rd with
  | .exact => b.expBound size.Rel v
  | .index _ _ _ => b.slopeBound (b.expBound size.Rel v) (rd.double b x) v

/-- The call. `KMax` bounds the output: `out_kmax`, or the growth over the input where the output wraps. -/
noncomputable def expCall (x : ℚ) (Mag E KMax W : ℕ) (quick : ℕ → Quick) : Call where
  y := exp x
  exact := if x = 0 then some 1 else none
  steps := steps (expCore KMax x) quick (precisions W (max (deepScaled Mag 1443) (2 * (64 * E))))

set_option maxHeartbeats 1000000 in
/-- **exp stores the same result in every build**, for `|x| ≤ 700`: every output grid of a 64-bit notch whose first
point past its end is at most `2^KMax` (or that wraps, where `2^KMax` is past every result), every input that the tier
reads exactly or as an index on a 64-bit notch, and every size of the kernel. -/
theorem exp_determinism {o : Out} (ho : o.Small) (size : ExpSize) {x : ℚ} (hx : |(x : ℝ)| ≤ 700)
    {rd : Reading} (hrd : rd.Fits x) {Mag E KMax W : ℕ} (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hE : 1 ≤ E)
    (hW : 16 ≤ W) (hK : o.policy = .wrap → exp x < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (expCall x Mag E KMax W quick).tableEntry o n = some s)
      ∨ (b.fpDecide o (b.expValue size.N (rd.double b x)) (expAttemptBound b size x rd)).bind (o.finish false) = some s)
    (b₁ b₂ : Build) :
    (expCall x Mag E KMax W quick).result o fast b₁ = (expCall x Mag E KMax W quick).result o fast b₂ := by
  have kernel : ∀ b : Build, KernelResult (b.expValue size.N (rd.double b x)) (expAttemptBound b size x rd) (exp x) :=
    fun b => by
    cases rd with
    | exact =>
      exact exp_kernel b size.h₁ size.h₂ hrd (by linarith [show |(x : ℝ)| ≤ 700 from hx]) size.hRel (.inl ⟨rfl, rfl⟩)
    | index p q j =>
      obtain ⟨p₀, q₀, -, q₁, e⟩ := hrd
      have near := inputDouble_err b p₀ q₀ q₁ j
      have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
      rw [← e'] at near
      have small : |b.inputDouble p q j| ≤ 701 := by
        have : |b.inputDouble p q j| ≤ |(x : ℝ)| + |b.inputDouble p q j - x| := by
          calc _ = |(x : ℝ) + (b.inputDouble p q j - x)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        norm_num at near; linarith
      exact exp_kernel b size.h₁ size.h₂ (b.rnd_double _) small size.hRel (.inr ⟨near, rfl⟩)
  have hx₁ : |(x : ℝ)| ≤ 1024 := by linarith
  -- a stand-in past 2^KMax stores what the true value does
  have beyond : ∀ a : Approx, a = ⟨1, -(KMax + 2), 0⟩ → 2 ^ KMax ≤ exp x →
      o.store (o.exactIndex a.value a.scale) = o.correct (exp x) := fun a ha h => by
    have hw : o.policy ≠ .wrap := fun hw => absurd (hK hw) (not_lt.2 h)
    have last := hK' hw
    have past : ∀ y : ℝ, 2 ^ KMax ≤ y → o.last < round o.mode (o.index y) := fun y hy => by
      have h₁ := round_mono o.mode (last.trans (o.index_mono hy))
      have h₂ := round_int o.mode (o.last + 1)
      push_cast at h₂
      rw [h₂] at h₁; omega
    have p₁ := past _ h
    have p₂ : o.last < o.exactIndex a.value a.scale := by
      rw [o.exactIndex_eq, ha]
      refine past _ ?_
      simp only [Int.cast_one, one_mul, neg_neg]
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hr := o.hr
    unfold Out.correct Out.store
    rw [ite_eq_right (by omega), ite_eq_left p₂, ite_eq_right (by omega), ite_eq_left p₁]
    cases hp : o.policy <;> simp_all
  refine one_input ho (inRange := false) (value := fun b => b.expValue size.N (rd.double b x))
    (bound := fun b => expAttemptBound b size x rd) (by simp) kernel (fun r h => ?_) (fun s h j hj => ?_)
    (fun _ b j hj => ?_) hf b₁ b₂
  · unfold expCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀
    rw [Option.some.injEq] at h; simp [← h, h₀]
  · -- what a precision decides is right
    simp only [expCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    rcases expCore_spec KMax (mem_precisions hW hV) hx₁ with ⟨ha, hb⟩ | ⟨ha, -⟩
    · have : o.exactIndex (expCore KMax x V).value (expCore KMax x V).scale = j := by
        simpa [Out.settle, Out.decide, ha] using hj
      rw [← this]; exact beyond _ ha hb
    · refine o.settle_sound ?_ ha hj
      exact hq V
  · -- no guess: the last precision decides
    obtain ⟨V, hV, hV'⟩ := exists_deep W (max (deepScaled Mag 1443) (2 * (64 * E)))
    have V₁ : 144 ≤ V := by omega
    -- 1.443 bits for each unit of |x|, or the step's limit, which is enough for 700
    have V₂ : 2048 ≤ V ∨ 2 ^ Mag * 1443 ≤ 1000 * V := by unfold deepScaled at hV'; split_ifs at hV' <;> omega
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    obtain ⟨k₁, k₂, k₃, k₄⟩ := kernel b
    rcases expCore_spec KMax (by omega : 16 ≤ V) hx₁ with ⟨ha, -⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · rw [ha]; simp [Out.decide]
    have reach : -(V + 8 + KMax + 1 : ℝ) * log 2 ≤ x := by
      have l := log_two_gt_d9
      have V₂' : |(x : ℝ)| * 1443 ≤ 1000 * V := by
        rcases V₂ with h | h
        · have : (2048 : ℝ) ≤ V := by exact_mod_cast h
          linarith
        · have : (2 : ℝ) ^ Mag * 1443 ≤ 1000 * V := by exact_mod_cast h
          linarith
      have := neg_abs_le (x : ℝ)
      have K₀ : (0 : ℝ) ≤ KMax := by positivity
      nlinarith
    have rel := h₄ reach
    -- n bits against an error that grows with n
    set n := V + KMax with hn
    have grow : ∀ m : ℕ, 144 ≤ m → 4 * m + 6024 ≤ 2 ^ (m - 130) := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [show m + 1 - 130 = m - 130 + 1 by omega, pow_succ]; omega
    have err : (2 * (expCore KMax x V).error : ℝ) ≤ 2 ^ (n - 130) := by
      have := grow n (by omega)
      have : 2 * (expCore KMax x V).error ≤ 2 ^ (n - 130) := by omega
      exact_mod_cast this
    refine decide_of_fp b ho k₁ k₂ k₃ k₄ hj h₁ h₃ ?_
    have by_bound : exp x ≤ expAttemptBound b size x rd * (1 / U + 1.2) := by
      have hU := U_pos
      have : |b.expValue size.N (rd.double b x)| ≤ expAttemptBound b size x rd * (1 / U) := by
        rw [mul_one_div, le_div_iff₀ hU]; linarith
      have := (abs_le.1 k₄).1
      have := le_abs_self (b.expValue size.N (rd.double b x))
      linarith
    have B₀ : 0 < expAttemptBound b size x rd := lt_of_lt_of_le (by positivity) k₂
    have sc : (2 : ℝ) ^ (-((V + 8 + KMax : ℕ) : ℤ)) * 2 ^ (n - 130) = 1 / 2 ^ 138 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      have : -((V + 8 + KMax : ℕ) : ℤ) + ((n - 130 : ℕ) : ℤ) = -138 := by omega
      rw [this, zpow_neg, one_div]; rfl
    generalize expAttemptBound b size x rd = B at *
    calc _ ≤ 2 ^ (n - 130) * (1.5 * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp x) := by gcongr
      _ = 1.5 * (2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * 2 ^ (n - 130)) * exp x := by ring
      _ ≤ 1.5 * (1 / 2 ^ 138) * (B * (1 / U + 1.2)) := by rw [sc]; gcongr
      _ ≤ _ := by
        have : 1.5 * (1 / 2 ^ 138) * (1 / U + 1.2) ≤ 0.05 := by rw [U_val]; norm_num
        nlinarith

end Libq
