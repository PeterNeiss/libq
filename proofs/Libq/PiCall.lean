module

public import Libq.PiPair

/-!
# The functions across π store the same result in every build

`units/math.hpp`: sin, cos and tan of angles with a factor of π, arcs into such units, and `value_cast` across π.
Each has a double tier, a double-double one and the integer path. The frame here is `every_tier`, and each function says how
the integer path decides wherever its fast tiers do.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The frame -/

/-- **The frame of the π functions**: `last` says that some precision of the integer path decides wherever the double tier
does, and `narrow` the same for the double-double one. -/
theorem pi_frame {c : Call} {o : Out} {run : ℕ → Approx} {Ws : List ℕ} {quick : ℕ → Quick}
    (hs : c.steps = steps run quick Ws) (holds : ∀ V ∈ Ws, (run V).Holds c.y)
    (exact_eq : ∀ r, c.exact = some r → c.y = r)
    (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (ho : dbl = true → o.Small) {value bound : Build → ℝ} {pole : Build → Prop}
    (double : dbl = true → ∀ b j, ¬pole b → b.fpDecide o (value b) (bound b) = some j →
      KernelResult (value b) (bound b) c.y)
    (last : dbl = true → c.exact = none → ∀ b j, ¬pole b → b.fpDecide o (value b) (bound b) = some j →
      ∃ V ∈ Ws, (o.decide (run V)).isSome)
    {dd : Bool} {lo hi margin : ℝ} (hd : dd = true → DdConsts o lo hi margin) {ddv : Build → Bool → DD ℝ}
    {ddb : Build → Bool → ℝ} {far : Build → Bool → Prop}
    (ddk : dd = true → ∀ b full, ¬far b full → DdResult (ddv b full) (ddb b full) c.y ∧ (c.exact = none → c.Narrow o))
    {fast : Build → Option Stored} {inRange : Bool}
    (hf : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬pole b ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, ¬far b full ∧ b.ddAnswer o inRange lo hi margin (ddv b full) (ddb b full) = some s))
    (hr : inRange = true → o.Holds c.y) (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  refine every_tier (inRange := inRange) hr exact_eq (fun s h j hj => ?_) ho (value := value) (bound := bound)
    (pole := pole) (fun hb b j np hj => ⟨double hb b j np hj, fun hz => ?_⟩) hd (ddv := ddv) (ddb := ddb) (far := far) ddk hf
    b₁ b₂
  · rw [hs] at h
    simp only [steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (holds V hV) hj
    exact hq V
  · obtain ⟨V, hV, hd⟩ := last hb hz b j np hj
    exact .inl ⟨_, by rw [hs]; exact List.mem_map.2 ⟨V, hV, rfl⟩, rfl, hd⟩

/-- A precision past 4·W narrows its interval far below the part of a notch that the double-double tier's margin leaves. -/
theorem pi_narrow {c : Call} {o : Out} {run : ℕ → Approx} {Ws : List ℕ} {quick : ℕ → Quick} (hs : c.steps = steps run quick Ws)
    {V W : ℕ} (hV : V ∈ Ws) (h : W + 48 ≤ V) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9)) (holds : (run V).Holds c.y)
    (ne : (run V).error ≠ 2 ^ 64 - 1) (w : 2 * ((run V).error : ℝ) * 2 ^ (-(run V).scale) ≤ 1 / 2 ^ V) : c.Narrow o := by
  refine ⟨_, by rw [hs]; exact List.mem_map.2 ⟨V, hV, rfl⟩, rfl, .inr ⟨holds, ne, ?_⟩⟩
  have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
  calc _ ≤ 1 / 2 ^ V * 2 ^ ((W : ℤ) - 9) := mul_le_mul w hf' f₀ (by positivity)
    _ = 2 ^ (-(V : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div]
    _ ≤ 2 ^ (-57 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by rw [U_val]; norm_num

theorem exists_last {W bits : ℕ} (hb : bits ≤ 2048) : ∃ V ∈ precisions W bits, 4 * W ≤ V ∧ W + bits ≤ V := by
  unfold precisions
  rw [min_eq_left hb]
  split_ifs with h
  · exact ⟨W + bits, by simp, by omega, le_rfl⟩
  · exact ⟨4 * W, by simp, le_rfl, by omega⟩

/-- **The last precision decides** where the double tier does, for a core within `CoreSpec` at sh bits past each
precision and a value at least 2^-(W + bits + sh + 2) from 0. -/
theorem pi_last {o : Out} {run : ℕ → Approx} {y : ℝ} {W bits sh : ℕ} (hW : 16 ≤ W) (hb : bits ≤ 2048)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9)) (core : ∀ V ∈ precisions W bits, CoreSpec (run V) y (V + sh))
    (gap : 1 / 2 ^ (W + bits + sh + 2) ≤ |y|) (b : Build) (ho : o.Small) {v bound : ℝ} (K : KernelResult v bound y)
    {j : ℤ} (hj : b.fpDecide o v bound = some j) : ∃ V ∈ precisions W bits, (o.decide (run V)).isSome := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  obtain ⟨V, hV, h₁, h₂⟩ := exists_last (W := W) hb
  have c := core V hV
  refine ⟨V, hV, decides_of_kernel b ho K hj c.holds c.error ?_ ?_⟩
  · have w := c.width
    have e : (1 : ℝ) / 2 ^ (V + sh + 4) * 2 ^ ((W : ℤ) - 9) ≤ 2 ^ (-61 : ℤ) := by
      rw [one_div, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    calc _ ≤ (1 : ℝ) / 2 ^ (V + sh + 4) * 2 ^ ((W : ℤ) - 9) := mul_le_mul w hf' f₀.le (by positivity)
      _ ≤ 2 ^ (-61 : ℤ) := e
      _ ≤ _ := by norm_num
  · refine lt_of_le_of_lt c.width (lt_of_lt_of_le ?_ gap)
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

/-! ## value_cast across π -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `value_cast`'s double tier: c = fl(π/B) or fl(1/fl(π·B)), and the value (j·A)·c of j·A, a double exactly. -/
def piCastConst (up : Bool) (B : α) : α := if up then b.rnd ((piDouble : α) / B) else b.rnd (1 / b.rnd ((piDouble : α) * B))
def piCastDouble (up : Bool) (ja B : α) : α := b.rnd (ja * b.piCastConst up B)
def piCastBound (v : α) : α := b.rnd (1 / 2 ^ 50 * |v|)

end Machine

/-- **The last precision of `pi_scale_core`** decides where a double bound of 2^-50·|v| does: its interval of width 2^-V
is a sixteenth of what the rest of the cores give, which that bound leaves room for. -/
theorem piCast_last {o : Out} {run : ℕ → Approx} {y : ℝ} {W bits : ℕ} (hW : 16 ≤ W) (hb : bits ≤ 2048)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    (core : ∀ V, (run V).Holds y ∧ (run V).error ≠ 2 ^ 64 - 1 ∧ 2 * ((run V).error : ℝ) * 2 ^ (-(run V).scale) = 1 / 2 ^ V)
    (gap : 1 / 2 ^ (W + bits - 1) ≤ |y|) (b : Build) (ho : o.Small) {v bound : ℝ} (K : KernelResult v bound y)
    (tight : |v - y| + 1 / 2 ^ 55 * |v| ≤ 5 / 4 * bound) {j : ℤ} (hj : b.fpDecide o v bound = some j) :
    ∃ V ∈ precisions W bits, (o.decide (run V)).isSome := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  obtain ⟨V, hV, h₁, h₂⟩ := exists_last (W := W) hb
  obtain ⟨hh, ne, w⟩ := core V
  refine ⟨V, hV, ?_⟩
  set g := 2 * ((run V).error : ℝ) * 2 ^ (-(run V).scale) with hg
  have w₁ : g * o.factor ≤ 1 / 2 ^ 57 := by
    rw [w]
    calc 1 / 2 ^ V * o.factor ≤ 1 / 2 ^ V * 2 ^ ((W : ℤ) - 9) := by gcongr
      _ = 2 ^ (-(V : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div]
      _ ≤ 2 ^ (-57 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [zpow_neg, one_div]; rfl
  obtain ⟨k₁, k₂, k₃, k₄⟩ := K
  rcases le_total (|y| * o.factor) (9 / 20) with small | big
  · refine decide_near_zero hh ne (w₁.trans (by norm_num)) ?_ small
    rw [← hg, w]
    refine lt_of_lt_of_le ?_ gap
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  refine decide_of_fp' b ho k₁ k₂ k₃ hj hh ne ?_
  rw [← hg]
  refine le_of_mul_le_mul_right ?_ f₀
  have B₀ : 0 < bound := lt_of_lt_of_le (by positivity) k₂
  have tri : |y| ≤ |v| + |v - y| := by
    calc |y| = |v - (v - y)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have k₄' : |v - y| * o.factor ≤ 1.2 * bound * o.factor := by gcongr
  have k₅' : (|v - y| + 1 / 2 ^ 55 * |v|) * o.factor ≤ 5 / 4 * bound * o.factor := by gcongr
  -- |v|·factor is at least about 9/20, so 2^-55·|v|·factor is past 2^-57
  have vf : 9 / 20 ≤ (|v| + |v - y|) * o.factor := le_trans big (by gcongr)
  have vy : |v - y| * o.factor ≤ 5 / 4 * bound * o.factor := by nlinarith [abs_nonneg v]
  rcases le_total (bound * o.factor) (1 / 2 ^ 50) with c | c
  · have : |v - y| * o.factor ≤ 1.2 / 2 ^ 50 := by nlinarith
    have : 0.4499 ≤ |v| * o.factor := by norm_num at this ⊢; nlinarith
    nlinarith
  · nlinarith [abs_nonneg v, abs_nonneg (v - y)]

set_option maxHeartbeats 1000000 in
/-- **value_cast's double tier**: (j·A)·c within 3.4·U of t·π^±1, t = j·A/B, for j·A an integer below 2^53 and
0 < B < 2^52: well inside the bound 2^-50·|v| the code adds. -/
theorem piCast_kernel (b : Build) (up : Bool) {ja : ℤ} {B : ℕ} (hja : ja ≠ 0) (hja' : |ja| < 2 ^ 53) (hB : 0 < B)
    (hB' : B < 2 ^ 52) :
    KernelResult (b.piCastDouble up ja B) (b.piCastBound (b.piCastDouble up ja B)) (piScaleValue up (ja / B))
      ∧ |b.piCastDouble up ja B - piScaleValue up (ja / B)| + 1 / 2 ^ 55 * |b.piCastDouble up ja B|
        ≤ 5 / 4 * b.piCastBound (b.piCastDouble up ja B) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  have B₀ : (0 : ℝ) < B := by exact_mod_cast hB
  have B₁ : (B : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hB'.le
  have j₁ : (1 : ℝ) ≤ |(ja : ℝ)| := by
    have : (1 : ℤ) ≤ |ja| := Int.one_le_abs hja
    exact_mod_cast this
  have j₂ : |(ja : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hja'.le
  have low : ∀ {z : ℝ}, 1 / 2 ^ 54 ≤ z → 2 ^ (-900 : ℤ) ≤ z := fun {z} h => by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 54 := by
      rw [show (-900 : ℤ) = -((900 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith
  -- π's double, relatively
  have P : Rel ((piDouble : ℚ) : ℝ) π 0.36 := ⟨pi_pos, by
    have := piDouble_near
    have : 1.104 * U ≤ 0.36 * U * π := by nlinarith
    linarith⟩
  have Bx : Rel (B : ℝ) B 0 := Rel.refl B₀
  -- the constant
  set ct : ℝ := if up then π / B else 1 / (π * B) with hct
  have hc : Rel (b.piCastConst up B) ct 2.37 := by
    unfold Machine.piCastConst
    rw [hct]
    split_ifs
    · have d := P.div Bx (by norm_num) (by norm_num)
      have : 1 / 2 ^ 54 ≤ π / B := by rw [div_le_div_iff₀ (by positivity) B₀]; nlinarith
      exact (d.rnd b (by norm_num) (low this)).mono (by norm_num)
    · have B1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
      have m := (P.mul Bx (by norm_num) (by norm_num)).rnd b (by norm_num) (low (by nlinarith))
      have i := m.inv (by norm_num)
      have : 1 / 2 ^ 54 ≤ (π * B)⁻¹ := by
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have r := i.rnd b (by norm_num) (low this)
      simp only [one_div] at r ⊢
      exact r.mono (show _ ≤ (2.37 : ℝ) by norm_num)
  have ct₀ : 1 / 2 ^ 54 ≤ ct := by
    rw [hct]; split_ifs
    · rw [div_le_div_iff₀ (by positivity) B₀]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  -- the value, by |j·A| and its sign
  have hv : Rel (b.rnd (|(ja : ℝ)| * b.piCastConst up B)) (|(ja : ℝ)| * ct) 3.4 := by
    have m := (Rel.refl (by positivity : (0 : ℝ) < |(ja : ℝ)|)).mul hc (by norm_num) (by norm_num)
    have : 1 / 2 ^ 54 ≤ |(ja : ℝ)| * ct := by nlinarith
    exact (m.rnd b (by norm_num) (low this)).mono (by norm_num)
  have yv : piScaleValue up (ja / B) = ja * ct := by
    unfold piScaleValue; rw [hct]; split_ifs <;> field_simp
  have sgn : |b.piCastDouble up ja B - ja * ct| = |b.rnd (|(ja : ℝ)| * b.piCastConst up B) - |(ja : ℝ)| * ct|
      ∧ |b.piCastDouble up ja B| = |b.rnd (|(ja : ℝ)| * b.piCastConst up B)| := by
    unfold Machine.piCastDouble
    rcases le_or_gt 0 (ja : ℝ) with h | h
    · rw [abs_of_nonneg h]; exact ⟨rfl, rfl⟩
    · rw [abs_of_neg h, neg_mul, b.rnd_neg, show (ja : ℝ) * b.piCastConst up B = -(-(ja : ℝ) * b.piCastConst up B) by
        ring, b.rnd_neg, abs_neg, show -b.rnd (-(ja : ℝ) * b.piCastConst up B) - ja * ct
          = -(b.rnd (-(ja : ℝ) * b.piCastConst up B) - -(ja : ℝ) * ct) by ring, abs_neg]
      constructor <;> simp only [neg_neg]
  rw [yv]
  obtain ⟨s₁, s₂⟩ := sgn
  set w := b.rnd (|(ja : ℝ)| * b.piCastConst up B)
  set Y := |(ja : ℝ)| * ct with hY
  have Y₀ : 1 / 2 ^ 54 ≤ Y := by rw [hY]; nlinarith
  have e₁ := hv.err
  obtain ⟨w₁, w₂⟩ := hv.bounds (by norm_num)
  have wp : 0 < w := lt_of_lt_of_le (by positivity) w₁
  -- the bound is 2^-50·|v| exactly but for η
  set v := b.piCastDouble up ja B
  have av : |v| = w := by rw [s₂, abs_of_pos wp]
  have bd : |b.piCastBound v - 1 / 2 ^ 50 * w| ≤ η := by
    unfold Machine.piCastBound
    rw [av]
    have := b.rnd_mul_zpow (b.rnd_double (|(ja : ℝ)| * b.piCastConst up B)) (-50)
    rwa [show (1 : ℝ) / 2 ^ 50 * w = w * 2 ^ (-50 : ℤ) by rw [zpow_neg]; norm_num; ring]
  have ηw : η ≤ 1e-20 * U * w := by
    have : η ≤ 1 / 2 ^ 250 := η_tiny.trans (pow_le_pow' (by norm_num))
    have : (1 : ℝ) / 2 ^ 250 ≤ 1e-20 * U * (0.99 * (1 / 2 ^ 54)) := by rw [hU]; norm_num
    have : 0.99 * (1 / 2 ^ 54) ≤ w := by linarith
    have : 1e-20 * U * (0.99 * (1 / 2 ^ 54)) ≤ 1e-20 * U * w := by gcongr
    linarith
  obtain ⟨d₁, d₂⟩ := abs_le.1 bd
  have e₂ : |v - ja * ct| ≤ 3.5 * U * w := by
    rw [s₁]
    have : 3.4 * U * Y ≤ 3.4 * U * (w / 0.9999999) := by
      gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
    calc _ ≤ 3.4 * U * Y := e₁
      _ ≤ 3.4 * U * (w / 0.9999999) := this
      _ ≤ _ := by rw [mul_div_assoc']; rw [div_le_iff₀ (by norm_num)]; nlinarith
  have UW : 0 ≤ U * w := by positivity
  rw [av]
  refine ⟨⟨b.rnd_double _, ?_, ?_, ?_⟩, ?_⟩
  · have t₁ : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2 ^ 120 := by
      have : (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-120 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rwa [show (2 : ℝ) ^ (-120 : ℤ) = 1 / 2 ^ 120 by rw [zpow_neg, one_div]; rfl] at this
    have t₂ : 1 / 2 ^ 120 + 1e-20 * U * w ≤ 1 / 2 ^ 50 * w := by
      have : 0.99 * (1 / 2 ^ 54) ≤ w := by linarith
      rw [hU]; nlinarith
    linarith
  · rw [av, hU]; rw [hU] at UW ηw; norm_num at d₁ ηw ⊢; linarith
  · rw [hU] at UW ηw e₂; norm_num at d₁ e₂ ηw ⊢; linarith
  · rw [hU] at UW ηw e₂; norm_num at d₁ e₂ ηw ⊢; linarith

/-- The call `value_cast` across π of t = num/den (the input as held times the factor n/d, its sign in num): t·π or t/π
rounded once; exact at 0. -/
noncomputable def piCastCall (up : Bool) (Bits : ℕ) (num : ℤ) (den near W : ℕ) (quick : ℕ → Quick) : Call where
  y := piScaleValue up (num / den)
  exact := if num = 0 then some 0 else none
  steps := steps (piScaleCore up Bits num den) quick (precisions W near)

theorem piScale_gap (up : Bool) {num : ℤ} {den near : ℕ} (hn : num ≠ 0) (hd : 0 < den) (hden : den ≤ 2 ^ near) :
    1 / 2 ^ (near + 2) ≤ |piScaleValue up (num / den)| := by
  have π₁ := pi_gt_three; have π₂ := pi_lt_d2
  have d₀ : (0 : ℝ) < den := by exact_mod_cast hd
  have dn : (den : ℝ) ≤ 2 ^ near := by exact_mod_cast hden
  have n₁ : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have t : 1 / 2 ^ near ≤ |(num / den : ℝ)| := by
    rw [abs_div, abs_of_pos d₀, div_le_div_iff₀ (by positivity) d₀]; nlinarith
  have e : (1 : ℝ) / 2 ^ (near + 2) = 1 / 4 * (1 / 2 ^ near) := by rw [pow_add]; field_simp; norm_num
  unfold piScaleValue
  split_ifs
  · rw [abs_mul, abs_of_pos pi_pos]
    have : (0 : ℝ) ≤ 1 / 2 ^ near := by positivity
    nlinarith
  · rw [abs_div, abs_of_pos pi_pos, le_div_iff₀ pi_pos]
    have : (0 : ℝ) ≤ 1 / 2 ^ near := by positivity
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **value_cast across π stores the same result in every build**, for t = num/den with |t| ≤ 2^Bits and den ≤ 2^near
(`input_bits` of the input and the factor's bits: the deep step). The fast tiers read t as j·A/B, j·A an integer below
2^53 and B below 2^52 (`pi_scaled::ints`). -/
theorem piCast_determinism {o : Out} (up : Bool) {num : ℤ} {den : ℕ} (hd : 0 < den) {Bits near W : ℕ}
    (hB : |(num / den : ℝ)| ≤ 2 ^ Bits) (hden : den ≤ 2 ^ near) (hnb : near ≤ 2048) (hW : 16 ≤ W)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl dd : Bool} {ja : ℤ} {B : ℕ} (hints : dbl = true ∨ dd = true → (ja : ℝ) / B = num / den ∧ |ja| < 2 ^ 53 ∧ 0 < B ∧ B < 2 ^ 52)
    (hdbl : dbl = true → o.Small) {lo hi margin : ℝ} (hdd : dd = true → DdConsts o lo hi margin)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (piCastCall up Bits num den near W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (b.piCastDouble up ja B) (b.piCastBound (b.piCastDouble up ja B))).bind
          (o.finish false) = some s)
      ∨ (dd = true ∧ b.ddAnswer o false lo hi margin (b.piCastPair up ja B) (b.piCastPairBound (b.piCastPair up ja B).hi) = some s))
    (b₁ b₂ : Build) :
    (piCastCall up Bits num den near W quick).result o fast b₁ = (piCastCall up Bits num den near W quick).result o fast b₂ := by
  have exact_eq : ∀ r, (piCastCall up Bits num den near W quick).exact = some r
      → (piCastCall up Bits num den near W quick).y = r := fun r h => by
    unfold piCastCall at h ⊢; dsimp only at h ⊢; split_ifs at h with h0; cases h; simp [h0, piScaleValue]
  have holds : ∀ V ∈ precisions W near, (piScaleCore up Bits num den V).Holds (piCastCall up Bits num den near W quick).y :=
    fun V _ => (piScaleCore_spec up hd hB V).1
  -- the double-double tier
  have pairs : dd = true → ∀ (b : Build) (_ : Bool), ¬False → DdResult (b.piCastPair up ja B)
      (b.piCastPairBound (b.piCastPair up ja B).hi) (piCastCall up Bits num den near W quick).y
        ∧ ((piCastCall up Bits num den near W quick).exact = none → (piCastCall up Bits num den near W quick).Narrow o) :=
    fun h b _ _ => by
    obtain ⟨hr, h53, hB0, hB52⟩ := hints (.inr h)
    have k := piCastPair_result b up h53 hB0 hB52
    rw [hr] at k
    obtain ⟨V, hV, h₁, h₂⟩ := exists_last (W := W) hnb
    obtain ⟨s₁, s₂, s₃⟩ := piScaleCore_spec up hd hB V
    exact ⟨k, fun _ => pi_narrow rfl hV (by omega) hf' s₁ s₂ s₃.le⟩
  rcases eq_or_ne num 0 with rfl | hn
  · -- at 0 the double tier's answer is the exact one
    refine pi_frame (c := piCastCall up Bits 0 den near W quick) (inRange := false) rfl holds exact_eq hq (dbl := false) (by simp)
      (value := fun _ => 0) (bound := fun _ => 0) (pole := fun _ => False) (by simp) (by simp) hdd (far := fun _ _ => False) pairs
      (fun b s h => ?_) (by simp) b₁ b₂
    rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, h⟩
    · exact .inl h
    · left
      obtain ⟨hr, -, hB0, -⟩ := hints (.inl hb)
      have j0 : ja = 0 := by
        have : (ja : ℝ) / B = 0 := by rw [hr]; simp
        have B₀ : (B : ℝ) ≠ 0 := by exact_mod_cast hB0.ne'
        rw [div_eq_zero_iff] at this
        exact_mod_cast this.resolve_right B₀
      have v0 : b.piCastDouble up ((0 : ℤ) : ℝ) B = 0 := by
        unfold Machine.piCastDouble; rw [Int.cast_zero, zero_mul, b.rnd_eq isDouble_zero]
      have B0 : b.piCastBound (0 : ℝ) = 0 := by
        unfold Machine.piCastBound; rw [abs_zero, mul_zero, b.rnd_eq isDouble_zero]
      rw [j0, v0, B0] at h
      obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      have j₀ := fpDecide_zero b h₁
      refine ⟨0, ?_⟩
      have y0 : (piCastCall up Bits 0 den near W quick).y = 0 := by simp [piCastCall, piScaleValue]
      have r : round o.mode (o.index (piCastCall up Bits 0 den near W quick).y) = 0 := by
        rw [y0, o.index_eq, zero_mul]; exact_mod_cast round_int o.mode 0
      unfold Call.tableEntry
      rw [show (piCastCall up Bits 0 den near W quick).exact = some 0 by simp [piCastCall]]
      dsimp only
      have fin := o.finish_sound (inRange := false) (s := s) (y := (piCastCall up Bits 0 den near W quick).y) (by simp)
        (by rw [r, ← j₀]; exact h₂)
      rw [y0] at fin
      simp only [Rat.cast_zero]
      exact congrArg some fin.symm
    · exact .inr (.inr ⟨hb, true, not_false, h⟩)
  have jn : dbl = true → ja ≠ 0 := fun h hj => by
    obtain ⟨hr, -, hB0, -⟩ := hints (.inl h)
    have d₀ : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have : (num / den : ℝ) = 0 := by rw [← hr, hj]; simp
    rw [div_eq_zero_iff] at this
    exact hn (by exact_mod_cast this.resolve_right d₀)
  have kern : dbl = true → ∀ b : Build, KernelResult (b.piCastDouble up ja B) (b.piCastBound (b.piCastDouble up ja B))
      (piCastCall up Bits num den near W quick).y ∧ |b.piCastDouble up ja B - (piCastCall up Bits num den near W quick).y|
        + 1 / 2 ^ 55 * |b.piCastDouble up ja B| ≤ 5 / 4 * b.piCastBound (b.piCastDouble up ja B) := fun h b => by
    obtain ⟨hr, h53, hB0, hB52⟩ := hints (.inl h)
    have k := piCast_kernel b up (jn h) h53 hB0 hB52
    change KernelResult _ _ (piScaleValue up (num / den)) ∧ |_ - piScaleValue up (num / den)| + _ ≤ _
    rw [← hr]; exact k
  refine pi_frame (c := piCastCall up Bits num den near W quick) (inRange := false) rfl holds exact_eq hq (dbl := dbl) hdbl
    (value := fun b => b.piCastDouble up ja B) (bound := fun b => b.piCastBound (b.piCastDouble up ja B))
    (pole := fun _ => False) (fun h b j _ _ => (kern h b).1) (fun h _ b j _ hj => ?_) hdd (far := fun _ _ => False) pairs
    (fun b s h => ?_) (by simp) b₁ b₂
  · refine piCast_last hW hnb hf' (fun V => piScaleCore_spec up hd hB V) ?_ b (hdbl h) (kern h b).1 (kern h b).2 hj
    refine le_trans (pow_le_pow' (by omega)) (piScale_gap up hn hd hden)
  · rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨hb, not_false, h⟩)
    · exact .inr (.inr ⟨hb, true, not_false, h⟩)

end Libq
