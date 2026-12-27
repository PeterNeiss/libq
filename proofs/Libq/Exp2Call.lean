module

public import Libq.Exp2
public import Libq.ExpCall

/-!
# exp2 with its quick kernel

A call of `math::exp2`, where the quick kernel of a double (`quickExp2Parts_err`) goes before the double-double ones.
-/

@[expose] public section

namespace Libq
open Real

/-- The quick kernel as `one_input_quick` asks for it, with the code's bound of a pair. -/
theorem quickExp2_near (b : Build) {x qRel : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 1000) (h₁ : 6e-20 ≤ qRel) :
    (b.quickExp2Parts x).Near (exp (log 2 * x)) (8.4e-20 * (b.quickExp2Parts x).p + 40 * η)
        (8.4621e-5 * (b.quickExp2Parts x).p + 11 * η)
      ∧ 0 ≤ (b.quickExp2Parts x).p
      ∧ 5.01 * U * (8.4621e-5 * (b.quickExp2Parts x).p + 11 * η) + 10 * η ≤ b.ddExpBound qRel 0 x (b.quickExp2Parts x).p
      ∧ |(b.pairOf (b.quickExp2Parts x)).val - exp (log 2 * x)| ≤ 1.2 * b.ddExpBound qRel 0 x (b.quickExp2Parts x).p := by
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := quickExp2Parts_err b hx hx'
  obtain ⟨-, -, -, -, k₇, r₁, r₂⟩ := quickExp2_all b hx hx'
  change |(b.pairOf (b.quickExp2Parts x)).val - _| ≤ 6.5e-20 * (b.quickExp2Parts x).p + 30 * η at k₇
  change |(b.quickExp2Parts x).r| ≤ 3.1 * U * (b.quickExp2Parts x).p + 11 * η at r₁
  have hU := U_val
  have hη := η_pos
  have tiny := tiny_η
  have av : (b.quickExp2Parts x).a = (b.quickExp2Parts x).p := rfl
  set v := b.quickExp2Parts x
  have v₀ : 0 < v.p := lt_of_lt_of_le (by positivity) k₅
  have q₀ : 0 ≤ qRel := by linarith
  have qv : 6e-20 * v.p ≤ qRel * v.p := by gcongr
  rw [mul_comm (log 2) x]
  have ae : |v.a * v.e| ≤ v.p * 8.462e-5 := by rw [av, abs_mul, abs_of_pos v₀]; gcongr
  have w := abs_add_le (v.a * v.e) v.r
  refine ⟨⟨k₁, k₂, k₃, k₄.trans (by norm_num), by rw [hU] at r₁; linarith, k₆⟩, v₀.le, ?_⟩
  unfold Machine.ddExpBound
  rw [ite_eq_left rfl]
  have a₁ := prod_ge b 32 q₀ v₀.le
  generalize (1 : ℝ) / 2 ^ 500 = τ at *
  have p₀ : 0 ≤ b.prod 32 qRel v.p + τ := by rw [hU] at a₁; linarith
  have a₂ := rnd_ge b p₀
  rw [hU] at *
  exact ⟨by linarith, k₇.trans (by linarith)⟩

/-- At a whole number the first precision of the integer path has the exact power, so what the code recognises there
(`known_powers`) is an answer from the table, as `exp2_determinism` asks. -/
theorem exp2_known {o : Out} {x : ℚ} {k : ℤ} (hx : x = k) {Mag E KMax W : ℕ} (h₁ : k ≤ KMax) (h₂ : -((W + 8 + KMax + 2 : ℕ) : ℤ) ≤ k)
    (quick : ℕ → Quick) : (exp2Call x Mag E KMax W quick).tableEntry o 1 = some (o.correct (exp (log 2 * x))) := by
  have core : exp2Core KMax x W = ⟨1, -k, 0⟩ := by
    unfold exp2Core
    dsimp only
    rw [hx, Int.floor_intCast, ite_eq_right (by omega), ite_eq_right (by push_cast at h₂ ⊢; omega), ite_eq_left (by simp)]
  have y : exp (log 2 * (x : ℝ)) = ((1 : ℤ) : ℝ) * 2 ^ (-(-k)) := by
    rw [hx, Rat.cast_intCast, mul_comm, exp_int_mul_log_two, neg_neg, Int.cast_one, one_mul]
  unfold Call.tableEntry exp2Call Out.firstSlot steps precisions
  simp [core, Out.settle, Out.decide, Out.correct, y, o.exactIndex_eq]

/-- **exp2 stores the same result in every build**, for `|x| ≤ 1000`, under exp's conditions on the output;
`qu` says that the quick kernel of a double goes first. -/
theorem exp2_determinism {o : Out} {x : ℚ} (hx : |(x : ℝ)| ≤ 1000) {Mag E KMax W : ℕ} (hx' : |(x : ℝ)| ≤ 2 ^ Mag)
    (hE : 1 ≤ E) (hW : 16 ≤ W) (hK : o.policy = .wrap → exp (log 2 * x) < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    (t : TierUse o x W) (size : Exp2Size) (ddSize : DdExp2Size)
    {inside : Bool} (hin : inside = true → o.Holds (exp (log 2 * x))) {qu : Bool} {qMargin qRel qc : ℝ}
    (hqu : qu = true → t.dd = true ∧ QuickConsts o t.lo t.hi qMargin ∧ IsDouble (x : ℝ) ∧ 6e-20 ≤ qRel
      ∧ (o.Dyadic → o.factor ≤ 2 ^ 128 ∧ 8.99e-20 * o.factor ≤ qc))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (exp2Call x Mag E KMax W quick).tableEntry o n = some s)
      ∨ (t.dbl = true ∧ (b.fpDecide o (b.exp2Value size.N (t.rd.double b x)) (exp2AttemptBound b size x t.rd)).bind
          (o.finish false) = some s)
      ∨ (t.dd = true ∧ ∃ full, b.ddAnswer o inside t.lo t.hi t.margin (ddExp2Value b x t.ddRd full)
          (ddExp2AttemptBound b ddSize x t.ddRd full) = some s)
      ∨ (qu = true ∧ (b.ddAnswer o inside t.lo t.hi qMargin (b.quickPair o (b.pairOf (b.quickExp2Parts (x : ℝ))))
          (b.ddExpBound qRel 0 x (b.quickExp2Parts (x : ℝ)).p) = some s
        ∨ b.partsAnswer o inside (b.expPartsLimit qc (b.quickExp2Parts (x : ℝ)).p) (b.quickExp2Parts (x : ℝ)) = some s)))
    (b₁ b₂ : Build) :
    (exp2Call x Mag E KMax W quick).result o fast b₁ = (exp2Call x Mag E KMax W quick).result o fast b₂ := by
  have kernel : t.dbl = true → ∀ b, KernelResult (b.exp2Value size.N (t.rd.double b x)) (exp2AttemptBound b size x t.rd)
      (exp (log 2 * x)) := fun hb b => exp2_kernel b size hx (t.hdbl hb).2
  refine one_input_quick t kernel (fun hb b full => ddExp2_result b ddSize hx (t.hdd hb).2.1 full)
    (fun r h => by simp [exp2Call] at h) (fun s h j hj => ?_) (fun _ => ?_) (inside := inside) hin (qu := qu)
    (v := fun b => b.quickExp2Parts (x : ℝ)) (qMargin := qMargin)
    (qBound := fun b => b.ddExpBound qRel 0 x (b.quickExp2Parts (x : ℝ)).p)
    (limit := fun b => b.expPartsLimit qc (b.quickExp2Parts (x : ℝ)).p) (fun hb => ?_) hf b₁ b₂
  · simp only [exp2Call, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    rcases exp2Core_spec KMax (mem_precisions hW hV) x with ⟨ha, hb⟩ | ⟨ha, -⟩
    · have : o.exactIndex (exp2Core KMax x V).value (exp2Core KMax x V).scale = j := by
        simpa [Out.settle, Out.decide, ha] using hj
      rw [← this, ha]; exact standIn_store hK hK' hb
    · refine o.settle_sound ?_ ha hj
      exact hq V
  · obtain ⟨V, hV, hV'⟩ := exists_deep W (max (deepScaled Mag 1000) (2 * (64 * E)))
    have V₁ : W + 128 ≤ V := by omega
    have V₂ : |(x : ℝ)| ≤ V + 8 := by
      have : 2048 ≤ V ∨ 2 ^ Mag ≤ V := by unfold deepScaled at hV'; split_ifs at hV' <;> omega
      rcases this with h | h
      · have : (2048 : ℝ) ≤ V := by exact_mod_cast h
        linarith
      · have : (2 : ℝ) ^ Mag ≤ V := by exact_mod_cast h
        linarith
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    rcases exp2Core_spec KMax (by omega : 16 ≤ V) x with ⟨ha, -⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · left; rw [ha]; simp [Out.decide]
    refine resolves_rel t kernel (exp_pos _) h₃ h₁ (fun h => by rw [h] at h₂; norm_num at h₂) ?_
    have y₀ := exp_pos (log 2 * x)
    have p : 42 * (2 : ℝ) ^ (-((V + 8 + KMax : ℕ) : ℤ)) ≤ 2 ^ (-((KMax + W + 60 : ℕ) : ℤ)) := by
      calc _ ≤ (2 : ℝ) ^ (6 : ℤ) * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) := by gcongr; norm_num
        _ = 2 ^ (6 + -((V + 8 + KMax : ℕ) : ℤ)) := by rw [zpow_add₀ (by norm_num)]
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    calc _ = 2 * (2 ^ (-(exp2Core KMax x V).scale) * ((exp2Core KMax x V).error : ℝ)) := by ring
      _ ≤ 2 * (21 * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp (log 2 * x)) := mul_le_mul_of_nonneg_left (h₄ V₂) (by norm_num)
      _ = 42 * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp (log 2 * x) := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨h₀, hc, dx, h₁, h₂⟩ := hqu hb
    refine ⟨h₀, hc, fun b => ?_⟩
    obtain ⟨n, low, k₁, k₂⟩ := quickExp2_near b dx hx h₁
    refine ⟨_, _, n, k₁, k₂, fun hd => ?_⟩
    obtain ⟨f₁, f₂⟩ := h₂ hd
    exact expPartsLimit_le b low (by unfold Out.factor; positivity) f₁ f₂

end Libq
