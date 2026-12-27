module

public import Libq.Exp
public import Libq.ExpLike
public import Libq.QuickExp

/-!
# exp stores the same result in every build

A call of `math::exp`, with the kernels of both tiers and the integer path: no open hypothesis.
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

/-! ## The double-double tier's part -/

/-- The constants of the double-double kernels' bounds, for the lean one (`false`) and the full one. The lean one's
relative bound is one constant, with the reduction's error at 700 in it. -/
structure DdExpSize where
  Rel : Bool → ℝ
  Red : Bool → ℝ
  hLean : 2.603e-8 * U ≤ Rel false
  hFull : 19.41 / 2 ^ 106 ≤ Rel true
  hRed : 3 / 2 ^ 106 ≤ Red true
  hZero : Red false = 0
  top : ∀ full, Rel full ≤ 1 / 10 ^ 6 ∧ Red full ≤ 1 / 10 ^ 9

noncomputable def ddExpValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ :=
  if full then b.fullExp (b.ddRead x rd) else b.leanExp (b.ddRead x rd)
noncomputable def ddExpAttemptBound (b : Build) (size : DdExpSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead x rd
  let v := ddExpValue b x rd full
  b.ddInputBound rd (b.ddExpBound (size.Rel full) (size.Red full) X.hi v.hi) X.hi |v.hi|

/-- The relative bound of the double-double kernel at `x`. -/
noncomputable def DdExpSize.rel (size : DdExpSize) (full : Bool) (x : ℝ) : ℝ := size.Rel full + size.Red full * max 1 |x|

/-- The two kernels of exp at any pair up to 701. -/
theorem ddExp_near (b : Build) (size : DdExpSize) {X : DD ℝ} (r₁ : X.Ok) (X₁ : |X.hi| ≤ 701) (full : Bool) :
    (if full then b.fullExp X else b.leanExp X).Ok ∧ 2 ^ (-1015 : ℤ) ≤ (if full then b.fullExp X else b.leanExp X).hi
      ∧ |(if full then b.fullExp X else b.leanExp X).val - exp X.val|
        ≤ 1.0101 * size.rel full X.hi * (if full then b.fullExp X else b.leanExp X).hi + η
      ∧ 0 ≤ size.Red full ∧ 19 / 2 ^ 106 ≤ size.rel full X.hi ∧ size.rel full X.hi ≤ 1e-3 ∧ 0 ≤ size.Rel full := by
  have hU := U_val
  have M₁ := le_max_left 1 |X.hi|
  have M₂ : max 1 |X.hi| ≤ 701 := max_le (by norm_num) X₁
  unfold DdExpSize.rel
  set M := max 1 |X.hi|
  obtain ⟨s₁, s₂, s₃, s₄⟩ := (⟨size.hLean, size.hFull, size.hRed, size.hZero⟩ : _ ∧ _ ∧ _ ∧ _)
  have K₁ : size.Rel full + size.Red full * M ≤ 1e-3 := by
    obtain ⟨h₁, h₂⟩ := size.top full
    have : size.Red full * M ≤ 1 / 10 ^ 9 * 701 := mul_le_mul h₂ M₂ (by linarith) (by norm_num)
    norm_num at h₁ this ⊢; linarith
  cases full
  · obtain ⟨k₁, k₂, k₃, -⟩ := leanExp_err b r₁ X₁
    have v₀ : 0 ≤ (b.leanExp X).hi := le_trans (by positivity) k₂
    rw [s₄, zero_mul, add_zero] at K₁ ⊢
    refine ⟨k₁, k₂, k₃.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ v₀) le_rfl), le_rfl, ?_, K₁, ?_⟩
    · tri
    · rw [hU] at s₁; norm_num at s₁ ⊢; linarith
    · tri
  · obtain ⟨k₁, k₂, k₃, -⟩ := fullExp_err b r₁ X₁
    have v₀ : 0 ≤ (b.fullExp X).hi := le_trans (by positivity) k₂
    have r : 3 / 2 ^ 106 * M ≤ size.Red true * M := by gcongr
    have p₀ : (0 : ℝ) ≤ 3 / 2 ^ 106 * M := by positivity
    refine ⟨k₁, k₂, k₃.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ v₀) le_rfl), le_trans (by positivity) s₃, ?_, K₁, by linarith⟩
    · linarith
    · norm_num at p₀ s₂ r ⊢; linarith

theorem ddExp_result (b : Build) (size : DdExpSize) {x : ℚ} (hx : |(x : ℝ)| ≤ 700) {rd : DdReading} (hrd : rd.Fits x)
    (full : Bool) : DdResult (ddExpValue b x rd full) (ddExpAttemptBound b size x rd full) (exp x) := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b hrd
  unfold ddExpAttemptBound
  dsimp only
  have hU := U_val
  have tiny := tiny_η
  set X := b.ddRead (x : ℝ) rd with hX
  have X₁ : |X.hi| ≤ 701 := by
    have h₁ := r₁.hi_le
    have h₂ := abs_sub_abs_le_abs_sub X.val (x : ℝ)
    have h₃ : 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ 37.5 / 2 ^ 106 * 700 := by gcongr
    rw [hU] at h₁; norm_num at h₂ h₃ hx ⊢; linarith
  obtain ⟨-, s₂, s₃, s₄⟩ := (⟨size.hLean, size.hFull, size.hRed, size.hZero⟩ : _ ∧ _ ∧ _ ∧ _)
  obtain ⟨k₁, k₂, k₃, R₀, K₀, K₁, A₀⟩ := ddExp_near b size r₁ X₁ full
  change (ddExpValue b x rd full).Ok at k₁
  change _ ≤ (ddExpValue b x rd full).hi at k₂
  change |(ddExpValue b x rd full).val - _| ≤ _ * (ddExpValue b x rd full).hi + η at k₃
  have M₁ := le_max_left 1 |X.hi|
  unfold DdExpSize.rel at k₃ K₀ K₁
  set M := max 1 |X.hi| with hM
  set K := size.Rel full + size.Red full * M with hK
  set v := ddExpValue b x rd full
  have v₀ : 0 < v.hi := lt_of_lt_of_le (by positivity) k₂
  have va : |v.hi| = v.hi := abs_of_pos v₀
  -- the bound as the code rounds it
  have base : 0.999 * (K * v.hi) + 990 * η ≤ b.ddExpBound (size.Rel full) (size.Red full) X.hi v.hi := by
    unfold Machine.ddExpBound
    rw [← hM]
    have rel : 0.9999 * K - 3 * η ≤ (if size.Red full = 0 then size.Rel full else b.rnd (size.Rel full + b.prod 31 (size.Red full) M))
        ∧ 0 ≤ (if size.Red full = 0 then size.Rel full else b.rnd (size.Rel full + b.prod 31 (size.Red full) M)) := by
      split_ifs with h
      · rw [hK, h, zero_mul, add_zero]; exact ⟨by tri, A₀⟩
      · have ft : full = true := by cases full <;> [exact absurd s₄ h; rfl]
        have M₀ : 0 ≤ M := by linarith
        have a₁ := prod_ge b 31 R₀ M₀
        have RM : 0 ≤ size.Red full * M := by positivity
        have p₀ : 0 ≤ size.Rel full + b.prod 31 (size.Red full) M := by tri
        have a₂ := rnd_ge b p₀
        refine ⟨?_, b.rnd_nonneg p₀⟩
        rw [hK]; tri
    obtain ⟨e₁, e₂⟩ := rel
    set R := if size.Red full = 0 then size.Rel full else b.rnd (size.Rel full + b.prod 31 (size.Red full) M)
    have a₃ := prod_ge b 32 e₂ v₀.le
    have a₄ : (0.9999 * K - 3 * η) * v.hi ≤ R * v.hi := by gcongr
    -- 3η of the relative bound is far below it
    have small : 3 * η * v.hi ≤ 1e-6 * (K * v.hi) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ v₀.le
      have h₁ := η_le_200
      norm_num at h₁ K₀; linarith
    generalize (1 : ℝ) / 2 ^ 500 = τ at *
    have q₀ : 0 ≤ b.prod 32 R v.hi + τ := by tri
    have a₅ := rnd_ge b q₀
    tri
  have total := ddInputBound_ge b rd (x := X.hi) (slope := |v.hi|) (abs_nonneg _)
    (bound := b.ddExpBound (size.Rel full) (size.Red full) X.hi v.hi) (by
      have h₁ := η_le_200
      have h₂ : 1000 * η ≤ 1e-6 * K := by norm_num at h₁ K₀ ⊢; linarith
      have h₄ : 1000 * η * v.hi ≤ 1e-6 * K * v.hi := by gcongr
      rw [va]; tri)
  rw [va] at total
  have q₀ : 0 ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| := (abs_nonneg _).trans r₂
  set ρ := ((rd.rel : ℚ) : ℝ) * |X.hi| with hρ
  have ρv : 0 ≤ ρ * v.hi := by positivity
  rw [va]
  refine ⟨k₁, by tri, ?_⟩
  · -- e^X against the result, and the input's error
    have ηv : η ≤ 1e-9 * v.hi := by
      have e : η * 2 ^ 60 = 2 ^ (-1015 : ℤ) := by
        unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [← e] at k₂
      norm_num at k₂; linarith
    have val : |v.val| ≤ 1.001 * v.hi := by have := k₁.val_le; rw [va, hU] at this; linarith
    have eX : exp X.val ≤ 1.0031 * v.hi := by
      have h₁ := (abs_le.1 k₃).1
      have h₂ : K * v.hi ≤ 1e-3 * v.hi := by gcongr
      linarith [le_abs_self v.val]
    have ρ₁ : ρ ≤ 1e-20 := by
      rcases rd.rel_cases with h | h
      · rw [hρ, h]; norm_num
      · rw [hρ, h]
        calc _ ≤ 1 / (2 : ℝ) ^ 100 * 701 := by gcongr
          _ ≤ _ := by norm_num
    have move : |exp X.val - exp x| ≤ 1.005 * (ρ * v.hi) := by
      have e : exp X.val - exp x = -(exp X.val * (exp (x - X.val) - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
      have d : |(x : ℝ) - X.val| ≤ ρ := by rw [abs_sub_comm]; exact r₂
      have h := abs_exp_sub_one_le (d.trans (ρ₁.trans (by norm_num)))
      rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
      calc _ ≤ (1.0031 * v.hi) * (1.001 * ρ) := by gcongr; exact h.trans (by gcongr)
        _ = 1.0041031 * (ρ * v.hi) := by ring
        _ ≤ _ := by gcongr; norm_num
    calc |v.val - exp x| = |(v.val - exp X.val) + (exp X.val - exp x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by tri

/-- The quick kernels of exp and exp2 as `one_input_quick` asks for them, with the code's bound of a pair. -/
theorem quickExpOf_near (b : Build) {v : QuickParts ℝ} {x y qRel : ℝ} (h₁ : 6e-20 ≤ qRel) (av : v.a = v.p) (rd : IsDouble v.r)
    (k₁ : IsDouble v.p) (k₃ : 2 ^ (-1015 : ℤ) ≤ v.p) (k₅ : |(b.pairOf v).val - y| ≤ 6.5e-20 * v.p + 30 * η)
    (k₆ : |v.r| ≤ 3.1 * U * v.p + 11 * η) (k₇ : |v.e| ≤ 8.462e-5) :
    v.Near y (8.4e-20 * v.p + 40 * η) (8.4621e-5 * v.p + 11 * η) ∧ 0 ≤ v.p
      ∧ 5.01 * U * (8.4621e-5 * v.p + 11 * η) + 10 * η ≤ b.ddExpBound qRel 0 x v.p
      ∧ |(b.pairOf v).val - y| ≤ 1.2 * b.ddExpBound qRel 0 x v.p := by
  obtain ⟨-, d, -, e, -, k₈⟩ := quickExpOf_parts b av rd k₁ k₃ k₅ k₆ k₇
  have tiny := tiny_η
  have v₀ : 0 < v.p := lt_of_lt_of_le (by positivity) k₃
  have q₀ : 0 ≤ qRel := by linarith
  have qv : 6e-20 * v.p ≤ qRel * v.p := by gcongr
  have ae : |v.a * v.e| ≤ v.p * 8.462e-5 := by rw [av, abs_mul, abs_of_pos v₀]; gcongr
  refine ⟨⟨k₁, d, rd, e.trans (by norm_num), by tri, k₈⟩, v₀.le, ?_⟩
  unfold Machine.ddExpBound
  rw [ite_eq_left rfl]
  have a₁ := prod_ge b 32 q₀ v₀.le
  generalize (1 : ℝ) / 2 ^ 500 = τ at *
  have p₀ : 0 ≤ b.prod 32 qRel v.p + τ := by tri
  have a₂ := rnd_ge b p₀
  tri

/-- `quick_kernel<fp_exp>::limit`: half a notch less the bound of a value with the high part v, and the margin. -/
def Machine.expPartsLimit {α : Type} [Field α] [LinearOrder α] (b : Machine α) (qc v : α) : α :=
  b.rnd (v * -qc + (1 / 2 - 1 / 2 ^ 40))

/-- It leaves the bound that `parts_answer` asks for, of a kernel within `K` relatively. -/
theorem partsLimit_le (b : Build) {v f qc K : ℝ} (v₀ : 0 ≤ v) (f₀ : 0 ≤ f) (f₁ : f ≤ 2 ^ 128) (K₀ : 0 ≤ K) (h : 1.07 * K * f ≤ qc) :
    b.expPartsLimit qc v ≤ 1 / 2 - 1.0002 * ((K * v + 40 * η) * f) - 1.01 / 2 ^ 41 := by
  have ηs : η ≤ 1 / 2 ^ 200 := by tri
  have ηf : η * f ≤ 1 / 10 ^ 20 := by
    calc η * f ≤ 1 / 2 ^ 200 * 2 ^ 128 := by gcongr
      _ ≤ _ := by norm_num
  have vq := mul_le_mul_of_nonneg_left h v₀
  have vf : 0 ≤ K * (v * f) := by positivity
  have r := (abs_le.1 (b.rnd_err (v * -qc + (1 / 2 - 1 / 2 ^ 40)))).2
  have a := abs_add_le (v * -qc) (1 / 2 - 1 / 2 ^ 40)
  have q₀ : 0 ≤ v * qc := by linarith
  rw [mul_neg, abs_neg, abs_of_nonneg q₀, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 2 ^ 40)] at a
  unfold Machine.expPartsLimit
  rw [mul_neg] at r ⊢
  tri

theorem expPartsLimit_le (b : Build) {v f qc : ℝ} (v₀ : 0 ≤ v) (f₀ : 0 ≤ f) (f₁ : f ≤ 2 ^ 128) (h : 8.99e-20 * f ≤ qc) :
    b.expPartsLimit qc v ≤ 1 / 2 - 1.0002 * ((8.4e-20 * v + 40 * η) * f) - 1.01 / 2 ^ 41 :=
  partsLimit_le b v₀ f₀ f₁ (by norm_num) (le_trans (by norm_num; linarith) h)

set_option maxHeartbeats 1000000 in
/-- **exp stores the same result in every build**, for `|x| ≤ 700`: every output whose first point past its end is at most
`2^KMax` (or that wraps, where `2^KMax` is past every result), on the tiers as in `trig_determinism`. The quick kernel's
relative bound is `qRel`, and in parts the code takes the limit from a product of e^x's high part and a constant `qc`
(`expPartsLimit`). -/
theorem exp_determinism {o : Out} {x : ℚ} (hx : |(x : ℝ)| ≤ 700) {Mag E KMax W : ℕ} (hx' : |(x : ℝ)| ≤ 2 ^ Mag)
    (hE : 1 ≤ E) (hW : 16 ≤ W) (hK : o.policy = .wrap → exp x < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    (t : TierUse o x W) (hd : t.dd = true → W ≤ 2 ^ 20 ∧ KMax ≤ 2 ^ 20) (size : ExpSize) (ddSize : DdExpSize)
    {inside : Bool} (hin : inside = true → o.Holds (exp x)) {qu : Bool} {qMargin qRel qc : ℝ}
    (hqu : qu = true → t.dd = true ∧ QuickConsts o t.lo t.hi qMargin ∧ IsDouble (x : ℝ) ∧ 6e-20 ≤ qRel
      ∧ (o.Dyadic → o.factor ≤ 2 ^ 128 ∧ 8.99e-20 * o.factor ≤ qc))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (expCall x Mag E KMax W quick).tableEntry o n = some s)
      ∨ (t.dbl = true ∧ (b.fpDecide o (b.expValue size.N (t.rd.double b x)) (expAttemptBound b size x t.rd)).bind
          (o.finish false) = some s)
      ∨ (t.dd = true ∧ ∃ full, b.ddAnswer o inside t.lo t.hi t.margin (ddExpValue b x t.ddRd full)
          (ddExpAttemptBound b ddSize x t.ddRd full) = some s)
      ∨ (qu = true ∧ (b.ddAnswer o inside t.lo t.hi qMargin (b.quickPair o (b.pairOf (b.quickExpParts (x : ℝ))))
          (b.ddExpBound qRel 0 x (b.quickExpParts (x : ℝ)).p) = some s
        ∨ b.partsAnswer o inside (b.expPartsLimit qc (b.quickExpParts (x : ℝ)).p) (b.quickExpParts (x : ℝ)) = some s)))
    (b₁ b₂ : Build) :
    (expCall x Mag E KMax W quick).result o fast b₁ = (expCall x Mag E KMax W quick).result o fast b₂ := by
  have kernel : t.dbl = true → ∀ b, KernelResult (b.expValue size.N (t.rd.double b x)) (expAttemptBound b size x t.rd)
      (exp x) := fun hb b => by
    obtain ⟨dx, near⟩ := reading_near b (t.hdbl hb).2
    refine exp_kernel b size.h₁ size.h₂ dx (by tri) size.hRel ?_
    cases h : t.rd with
    | exact => exact .inl ⟨rfl, rfl⟩
    | index p q j => rw [h] at near; exact .inr ⟨near, rfl⟩
  have hx₁ : |(x : ℝ)| ≤ 1024 := by linarith
  refine one_input_quick t (inRange := false) (by simp) kernel
    (fun hb b full => ddExp_result b ddSize hx (t.hdd hb).2.1 full) (fun r h => ?_) (fun s h j hj => ?_) (fun _ => ?_)
    (inside := inside) hin (qu := qu) (v := fun b => b.quickExpParts (x : ℝ)) (qMargin := qMargin)
    (qBound := fun b => b.ddExpBound qRel 0 x (b.quickExpParts (x : ℝ)).p)
    (limit := fun b => b.expPartsLimit qc (b.quickExpParts (x : ℝ)).p) (fun hb => ?_) hf b₁ b₂
  · unfold expCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀
    rw [Option.some.injEq] at h; simp [← h, h₀]
  · simp only [expCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    rcases expCore_spec KMax (mem_precisions hW hV) hx₁ with ⟨ha, hb⟩ | ⟨ha, -⟩
    · have : o.exactIndex (expCore KMax x V).value (expCore KMax x V).scale = j := by
        simpa [Out.settle, Out.decide, ha] using hj
      rw [← this, ha]; exact standIn_store hK hK' hb
    · refine o.settle_sound ?_ ha hj
      exact hq V
  · -- the last precision: 1.443 bits for each unit of |x|, or the step's limit, which is enough for 700
    obtain ⟨V, hV, hV'⟩ := exists_deep W (max (deepScaled Mag 1443) (2 * (64 * E)))
    have V₁ : W + 128 ≤ V := by omega
    have V₂ : |(x : ℝ)| * 1443 ≤ 1000 * V := by
      have : 2048 ≤ V ∨ 2 ^ Mag * 1443 ≤ 1000 * V := by unfold deepScaled at hV'; split_ifs at hV' <;> omega
      rcases this with h | h
      · have : (2048 : ℝ) ≤ V := by exact_mod_cast h
        linarith
      · have : (2 : ℝ) ^ Mag * 1443 ≤ 1000 * V := by exact_mod_cast h
        linarith
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    rcases expCore_spec KMax (by omega : 16 ≤ V) hx₁ with ⟨ha, -⟩ | ⟨h₁, h₂, h₃, h₅, h₄⟩
    · left; rw [ha]; simp [Out.decide]
    have rel := h₄ (by nlinarith [log_two_gt_d9, neg_abs_le (x : ℝ), (KMax.cast_nonneg : (0 : ℝ) ≤ KMax)])
    -- the error grows with the bits n = V + KMax, and 2^j makes room for it
    have width : ∀ j : ℕ, 4 * (V + KMax) + 6024 ≤ 2 ^ j → 2 * ((expCore KMax x V).error : ℝ) * 2 ^ (-(expCore KMax x V).scale)
        ≤ 2 ^ ((j : ℤ) - (V + KMax + 7 : ℕ)) * exp x := fun j hj => by
      have err : 2 * ((expCore KMax x V).error : ℝ) ≤ 2 ^ j := by
        exact_mod_cast (by omega : 2 * (expCore KMax x V).error ≤ 2 ^ j)
      calc _ ≤ 2 ^ j * (1.5 * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp x) := by gcongr
        _ = 1.5 / 2 * (2 ^ (j : ℤ) * 2 ^ (-((V + KMax + 7 : ℕ) : ℤ))) * exp x := by
          rw [show -((V + 8 + KMax : ℕ) : ℤ) = -((V + KMax + 7 : ℕ) : ℤ) - 1 by push_cast; ring, zpow_sub_one₀ (by norm_num),
            zpow_natCast]; ring
        _ ≤ 1 * (2 ^ (j : ℤ) * 2 ^ (-((V + KMax + 7 : ℕ) : ℤ))) * exp x := by gcongr; norm_num
        _ = _ := by rw [one_mul, ← zpow_add₀ (by norm_num), sub_eq_add_neg]
    have grow : ∀ m : ℕ, 128 ≤ m → 4 * m + 8394632 ≤ 2 ^ (m - 100) := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [show m + 1 - 100 = m - 100 + 1 by omega, pow_succ]; omega
    refine resolves_rel t kernel (exp_pos _) h₅ h₁ h₃ ((width (V + KMax - 100) ?_).trans ?_)
      (fun hb => (width (V - W - 100) ?_).trans ?_)
    · have := grow (V + KMax) (by omega); omega
    · gcongr <;> [norm_num; omega]
    · have := grow (V - W) (by omega); have := hd hb; omega
    · gcongr <;> [norm_num; omega]
  · obtain ⟨h₀, hc, dx, h₁, h₂⟩ := hqu hb
    refine ⟨h₀, hc, fun b => ?_⟩
    obtain ⟨k₁, -, k₃, -, k₅, k₆, k₇⟩ := quickExp_all b dx hx
    obtain ⟨n, low, k₁, k₂⟩ := quickExpOf_near b h₁ rfl (b.rnd_double _) k₁ k₃ k₅ k₆ k₇ (v := b.quickExpParts (x : ℝ)) (x := x)
    refine ⟨_, _, n, k₁, k₂, fun hd => ?_⟩
    obtain ⟨f₁, f₂⟩ := h₂ hd
    exact expPartsLimit_le b low (by unfold Out.factor; positivity) f₁ f₂

end Libq
