module

public import Libq.TanDD
public import Libq.HypCall

/-!
# tan stores the same result in every build

A call of `math::tan` (radians), with the kernels of both tiers and the integer path: no open hypothesis. The deep step
matters as for sin: next to a multiple of π, and next to a pole, where the precisions up to the cap do not resolve cos.
-/

@[expose] public section

namespace Libq
open Real

/-- The call: a `trig_core` of `E` limbs with the deep extra `3·64·E`. `KMax` bounds the output (`out_kmax`). -/
noncomputable def tanCall (x : ℚ) (Mag E KMax W : ℕ) (quick : ℕ → Quick) : Call where
  y := Real.tan x
  exact := if x = 0 then some 0 else none
  steps := steps (tanCore Mag KMax x) quick (precisions W (3 * (64 * E)))

/-- What a precision of the integer path gives. -/
theorem tanCore_spec {Mag KMax W : ℕ} (hMag : 1 ≤ Mag) (hW : 16 ≤ W) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ Mag) :
    (tanCore Mag KMax x W).error = 2 ^ 64 - 1 ∧ |Real.cos x| * 2 ^ (W + KMax + 14) ≤ 40
    ∨ tanCore Mag KMax x W = ⟨1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ Real.tan x
    ∨ tanCore Mag KMax x W = ⟨-1, -(KMax + 2), 0⟩ ∧ Real.tan x ≤ -2 ^ KMax
    ∨ (tanCore Mag KMax x W).Holds (Real.tan x) ∧ (tanCore Mag KMax x W).error ≠ 2 ^ 64 - 1
      ∧ 2 * ((tanCore Mag KMax x W).error : ℝ) * 2 ^ (-(tanCore Mag KMax x W).scale)
        ≤ 51 * (1 + |Real.tan x|) ^ 2 * 2 ^ (-((W + KMax + 14 : ℕ) : ℤ)) := by
  have s := trigCore_holds hMag (by omega : 16 ≤ W + KMax + 4) 0 hx
  have c := trigCore_holds hMag (by omega : 16 ≤ W + KMax + 4) 1 hx
  have shape : ∀ shift, (trigCore Mag shift x (W + KMax + 4)).error ≤ 20
      ∧ (trigCore Mag shift x (W + KMax + 4)).scale = ((W + KMax + 14 : ℕ) : ℤ) := fun shift => by
    unfold trigCore; dsimp only
    exact ⟨(quadrantQ_error _ _ _).elim Eq.le fun h => h.le.trans (by norm_num), rfl⟩
  unfold Approx.Holds at s c
  rw [(shape 0).2, zpow_natCast] at s
  rw [(shape 1).2, zpow_natCast] at c
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, sin_add_pi_div_two] at s c
  exact tanQuotient_spec (by omega) (shape 0).1 (shape 1).1 s c

/-- Where tan is below 2^88, the deep step resolves it: outright, or to an interval that narrow. -/
theorem tanCore_deep {Mag E KMax W : ℕ} (hMag : 1 ≤ Mag) (hW : 16 ≤ W) (hE : 1 ≤ E) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ Mag)
    (cx : Real.cos x ≠ 0) (small : 1 + |Real.tan x| ≤ 2 ^ 88) (o : Out) :
    ∃ V ∈ precisions W (3 * (64 * E)), (o.decide (tanCore Mag KMax x V)).isSome
      ∨ ((tanCore Mag KMax x V).Holds (Real.tan x) ∧ (tanCore Mag KMax x V).error ≠ 2 ^ 64 - 1
        ∧ 2 * ((tanCore Mag KMax x V).error : ℝ) * 2 ^ (-(tanCore Mag KMax x V).scale)
          ≤ 51 * (1 + |Real.tan x|) ^ 2 * 2 ^ (-((W + KMax + 206 : ℕ) : ℤ))) := by
  obtain ⟨V, hV, hV'⟩ := exists_deep W (3 * (64 * E))
  have V₁ : W + 192 ≤ V := by omega
  refine ⟨V, hV, ?_⟩
  rcases tanCore_spec (KMax := KMax) hMag (by omega : 16 ≤ V) hx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h₁, h₂, h₃⟩
  · -- cos is resolved
    exfalso
    have one : 1 ≤ |Real.sin x| + |Real.cos x| := by
      have h := sin_sq_add_cos_sq (x : ℝ)
      rw [← sq_abs (Real.sin x), ← sq_abs (Real.cos x)] at h
      have := abs_nonneg (Real.sin x); have := abs_nonneg (Real.cos x)
      nlinarith
    have sc : |Real.sin x| = |Real.tan x| * |Real.cos x| := by rw [tan_eq_sin_div_cos, abs_div]; field_simp
    have big : (2 : ℝ) ^ 222 ≤ 2 ^ (V + KMax + 14) := pow_le_pow_right₀ (by norm_num) (by omega)
    have c₀ := abs_nonneg (Real.cos x)
    have : 1 * 2 ^ 222 ≤ (2 : ℝ) ^ 88 * 40 := by
      calc 1 * (2 : ℝ) ^ 222 ≤ (|Real.sin x| + |Real.cos x|) * 2 ^ (V + KMax + 14) := by gcongr
        _ = (1 + |Real.tan x|) * (|Real.cos x| * 2 ^ (V + KMax + 14)) := by rw [sc]; ring
        _ ≤ _ := by gcongr
    norm_num at this
  · left; rw [h]; simp [Out.decide]
  · left; rw [h]; simp [Out.decide]
  · refine .inr ⟨h₁, h₂, h₃.trans ?_⟩
    have : (2 : ℝ) ^ (-((V + KMax + 14 : ℕ) : ℤ)) ≤ 2 ^ (-((W + KMax + 206 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    gcongr

set_option maxHeartbeats 1000000 in
/-- **tan stores the same result in every build**, for `|x| ≤ 2^20` and every output that does not wrap (the code takes no
other), whose first points past its ends are at most `2^KMax` in magnitude. An input that the double tier does not read
exactly needs a notch of at most 1 there (`near_pole_ok`). The tiers are as in `trig_determinism`; they leave a call to the
integer path at a pole of their quotient, and the double-double one where its bound is infinite. `more` are the answers of a
further attempt with its own proof. -/
theorem tan_determinism_and {o : Out} (hw : o.policy ≠ .wrap) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {Mag E KMax W : ℕ} (hMag : 1 ≤ Mag)
    (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hE : 1 ≤ E) (hW : 16 ≤ W) (hK : (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    (hK' : o.index (-2 ^ KMax) ≤ (o.first : ℝ) - 1)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : TanSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x ∧ (rd = .exact ∨ o.p ≤ o.q))
    {dd : Bool} (ddSize : DdTrigSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x ∧ o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {more : Build → Stored → Prop} (hm : (dd = true → Real.cos x ≠ 0 → 1 + |Real.tan x| ≤ 2 ^ 67 →
        (tanCall x Mag E KMax W quick).exact = none → (tanCall x Mag E KMax W quick).Narrow o)
      → ∀ b s, more b s → ∃ a : Attempt, a.Proved o (tanCall x Mag E KMax W quick).y
        ∧ ((tanCall x Mag E KMax W quick).exact = none → o.Resolves (tanCall x Mag E KMax W quick).steps (tanCall x Mag E KMax W quick).y)
        ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (tanCall x Mag E KMax W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬b.tanPole size.NS (rd.double b x)
        ∧ (b.fpDecide o (tanValue b size x rd) (tanAttemptBound b size x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬ddTanFar b ddSize x ddRd full
        ∧ b.ddAnswer o false lo hi margin (ddTanValue b x ddRd full) (ddTanAttemptBound b ddSize x ddRd full) = some s)
      ∨ more b s)
    (b₁ b₂ : Build) :
    (tanCall x Mag E KMax W quick).result o fast b₁ = (tanCall x Mag E KMax W quick).result o fast b₂ := by
  have narrow : dd = true → Real.cos x ≠ 0 → 1 + |Real.tan x| ≤ 2 ^ 67 → (tanCall x Mag E KMax W quick).exact = none →
      (tanCall x Mag E KMax W quick).Narrow o := fun hb cx small _ => by
    obtain ⟨-, -, hfac⟩ := hdd hb
    obtain ⟨V, hV, h⟩ := tanCore_deep (KMax := KMax) hMag hW hE hx' cx (small.trans (by norm_num)) o
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    rcases h with h | ⟨h₁, h₂, h₃⟩
    · exact .inl h
    refine .inr ⟨h₁, h₂, ?_⟩
    have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
    have s : (2 : ℝ) ^ (-((W + KMax + 206 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) ≤ 2 ^ (-215 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    calc _ ≤ 51 * (1 + |Real.tan x|) ^ 2 * 2 ^ (-((W + KMax + 206 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by
          refine mul_le_mul h₃ hfac f₀ (by positivity)
      _ = 51 * (1 + |Real.tan x|) ^ 2 * (2 ^ (-((W + KMax + 206 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9)) := by ring
      _ ≤ 51 * (2 ^ 67) ^ 2 * 2 ^ (-215 : ℤ) := by gcongr
      _ ≤ _ := by rw [U_val]; norm_num
  refine every_tier_and (inRange := false) (by simp) (fun r h => ?_) (fun s h j hj => ?_) (dbl := dbl) (fun h => (hdbl h).1)
    (value := fun b => tanValue b size x rd) (bound := fun b => tanAttemptBound b size x rd)
    (pole := fun b => b.tanPole size.NS (rd.double b x)) (fun hb b j np hj => ?_) (dd := dd) (fun h => (hdd h).1)
    (ddv := fun b => ddTanValue b x ddRd) (ddb := fun b => ddTanAttemptBound b ddSize x ddRd)
    (far := fun b => ddTanFar b ddSize x ddRd) (fun hb b full near => ?_) (hm narrow) hf b₁ b₂
  · unfold tanCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀
    rw [Option.some.injEq] at h; simp [← h, h₀]
  · -- what a precision decides is right
    simp only [tanCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    change o.store j = o.correct (Real.tan x)
    rcases tanCore_spec (KMax := KMax) hMag (mem_precisions hW hV) hx' with ⟨h, -⟩ | ⟨h, p⟩ | ⟨h, p⟩ | ⟨h, -⟩
    · -- unresolved decides nothing
      have e₀ : (tanCore Mag KMax x V).error ≠ 0 := by rw [h]; norm_num
      simp [Out.settle, Out.decide, h] at hj
    · have : o.exactIndex 1 (-(KMax + 2 : ℤ)) = j := by simpa [Out.settle, Out.decide, h] using hj
      rw [← this]; exact standIn_store (fun h => absurd h hw) (fun _ => hK) p
    · have : o.exactIndex (-1) (-(KMax + 2 : ℤ)) = j := by simpa [Out.settle, Out.decide, h] using hj
      rw [← this]; exact standIn_store_neg (fun h => absurd h hw) (fun _ => hK') p
    · refine o.settle_sound ?_ h hj
      exact hq V
  · -- the double tier
    obtain ⟨ho, hrd, fine⟩ := hdbl hb
    obtain ⟨⟨k₁, k₂, k₃, k₄⟩, cx, w, small⟩ := tan_double b size ho hx hrd fine np hj
    refine ⟨⟨k₁, k₂, k₃, k₄⟩, fun _ => ?_⟩
    obtain ⟨V, hV, h⟩ := tanCore_deep (KMax := KMax) hMag hW hE hx' cx small o
    refine .inl ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    rcases h with h | ⟨h₁, h₂, h₃⟩
    · exact h
    refine decide_of_fp b ho k₁ k₂ k₃ k₄ hj h₁ h₂ (h₃.trans ?_)
    have s : (2 : ℝ) ^ (-((W + KMax + 206 : ℕ) : ℤ)) ≤ 2 ^ (-222 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have B₀ : 0 ≤ tanAttemptBound b size x rd := le_trans (by positivity) k₂
    calc _ ≤ 51 * (2 ^ 112 * tanAttemptBound b size x rd) * 2 ^ (-222 : ℤ) := by gcongr
      _ = 51 * 2 ^ 112 * 2 ^ (-222 : ℤ) * tanAttemptBound b size x rd := by ring
      _ ≤ _ := by gcongr; norm_num
  · -- the double-double tier
    obtain ⟨-, hrd, hfac⟩ := hdd hb
    obtain ⟨k, cx, small⟩ := ddTan_result b ddSize hx hrd full near
    exact ⟨k, narrow hb cx small⟩

/-- **tan stores the same result in every build**, for `|x| ≤ 2^20` and every output that does not wrap (the code takes no
other), whose first points past its ends are at most `2^KMax` in magnitude. An input that the double tier does not read
exactly needs a notch of at most 1 there (`near_pole_ok`). The tiers are as in `trig_determinism`; they leave a call to the
integer path at a pole of their quotient, and the double-double one where its bound is infinite. -/
theorem tan_determinism {o : Out} (hw : o.policy ≠ .wrap) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {Mag E KMax W : ℕ} (hMag : 1 ≤ Mag)
    (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hE : 1 ≤ E) (hW : 16 ≤ W) (hK : (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    (hK' : o.index (-2 ^ KMax) ≤ (o.first : ℝ) - 1)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : TanSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x ∧ (rd = .exact ∨ o.p ≤ o.q))
    {dd : Bool} (ddSize : DdTrigSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x ∧ o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (tanCall x Mag E KMax W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬b.tanPole size.NS (rd.double b x)
        ∧ (b.fpDecide o (tanValue b size x rd) (tanAttemptBound b size x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬ddTanFar b ddSize x ddRd full
        ∧ b.ddAnswer o false lo hi margin (ddTanValue b x ddRd full) (ddTanAttemptBound b ddSize x ddRd full) = some s))
    (b₁ b₂ : Build) :
    (tanCall x Mag E KMax W quick).result o fast b₁ = (tanCall x Mag E KMax W quick).result o fast b₂ :=
  tan_determinism_and hw hx hMag hx' hE hW hK hK' hq size hdbl ddSize hdd (more := fun _ _ => False) (fun _ _ _ h => h.elim)
    (fun b s h => (hf b s h).imp id (.imp id .inl)) b₁ b₂

end Libq
