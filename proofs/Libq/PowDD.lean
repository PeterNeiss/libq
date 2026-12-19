module

public import Libq.PowBase
public import Libq.ExpCall
public import Libq.LogCall

/-!
# pow on the double-double tier

`dd_attempt_pow` and `dd_attempt_pow_base` (include/q/math/detail/tiers.hpp): e^y of the double-double product
y = e·ln b, with either set of kernels. They answer where |y| is at most 700.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

/-- The sum that `exp_rel` starts and the exponent's and the inputs' parts continue, times the result. -/
def ddPowBound (er lb rb re v y e : α) : α :=
  let s := b.rnd (er + b.prod 60 (b.rnd (|e| * lb)) (1 + 1 / 2 ^ 40))
  let s := b.rnd (s + b.prod 61 (8 / 2 ^ 106) |y|)
  let s := b.rnd (s + b.prod 62 rb |e|)
  b.rnd (b.prod 64 |v| (b.rnd (s + b.prod 63 re |y|)) + 1 / 2 ^ 500)
/-- `c` is `mul_err + table_err + dd_input_rel`. -/
def ddPowBaseBound (er c v y : α) : α := b.rnd (b.prod 66 |v| (b.rnd (er + b.prod 65 c |y|)) + 1 / 2 ^ 500)
end Machine

/-! ## The exponent -/

/-- A double-double product against the true one, the factors' errors included. -/
theorem ddExponent_err (b : Build) {l e : DD ℝ} (ol : l.Ok) (oe : e.Ok) {ℓ δ : ℝ} (hl : |l.val - ℓ| ≤ δ) :
    (b.ddMul l e).Ok ∧ |(b.ddMul l e).val - e.val * ℓ| ≤ 8.03 * (U * U) * |(b.ddMul l e).hi| + 1.0001 * (|e.hi| * δ) + 20 * η
      ∧ |e.val * ℓ| ≤ 1.0001 * |(b.ddMul l e).hi| + 1.0001 * (|e.hi| * δ) + 20 * η
      ∧ |l.hi| * |e.hi| ≤ 1.0001 * |(b.ddMul l e).hi| + 9 * η := by
  have hU := U_val
  have hη := η_pos
  obtain ⟨o, m⟩ := b.ddMul_err ol oe
  set y := b.ddMul l e
  have δ₀ := (abs_nonneg _).trans hl
  have E₀ := abs_nonneg e.hi
  have ve : |e.val| ≤ 1.00001 * |e.hi| := by have := oe.val_le; rw [hU] at this; linarith
  have vl : |l.hi| ≤ 1.00001 * |l.val| := by have := ol.hi_le; rw [hU] at this; linarith [abs_nonneg l.val]
  have ve' : |e.hi| ≤ 1.00001 * |e.val| := by have := oe.hi_le; rw [hU] at this; linarith [abs_nonneg e.val]
  have vy : |y.val| ≤ 1.00001 * |y.hi| := by have := o.val_le; rw [hU] at this; linarith [abs_nonneg y.hi]
  have Y₀ := abs_nonneg y.hi
  have le : |l.hi| * |e.hi| ≤ 1.00003 * |l.val * e.val| := by
    rw [abs_mul]
    calc _ ≤ (1.00001 * |l.val|) * (1.00001 * |e.val|) := by gcongr
      _ = 1.0000200001 * (|l.val| * |e.val|) := by ring
      _ ≤ _ := by gcongr; norm_num
  have ly : |l.val * e.val| ≤ |y.val| + |y.val - l.val * e.val| := by
    calc |l.val * e.val| = |y.val - (y.val - l.val * e.val)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have P : |l.hi| * |e.hi| ≤ 1.0001 * |y.hi| + 9 * η := by
    have : 0 ≤ |l.hi| * |e.hi| := by positivity
    rw [hU] at m; linarith
  have d : |e.val * (l.val - ℓ)| ≤ 1.00001 * (|e.hi| * δ) := by
    rw [abs_mul, ← mul_assoc]; gcongr
  have Eδ : 0 ≤ |e.hi| * δ := by positivity
  refine ⟨o, ?_, ?_, P⟩
  · calc |y.val - e.val * ℓ| = |(y.val - l.val * e.val) + e.val * (l.val - ℓ)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at m ⊢; linarith
  · calc |e.val * ℓ| = |l.val * e.val - e.val * (l.val - ℓ)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by rw [hU] at m; linarith

/-! ## The bound -/

theorem rel_step (b : Build) (n : ℕ) {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0.999999 * (s + x * y) - 3 * η ≤ b.rnd (s + b.prod n x y) ∧ 0 ≤ b.rnd (s + b.prod n x y) := by
  have hU := U_val
  have hη := η_pos
  have xy : 0 ≤ x * y := by positivity
  have p₀ : 0 ≤ b.prod n x y := by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  have a₁ := prod_ge b n hx hy
  have a₂ := rnd_ge b (add_nonneg hs p₀)
  exact ⟨by rw [hU] at *; linarith, b.rnd_nonneg (add_nonneg hs p₀)⟩

/-- The relative part times the result, and tiny. -/
theorem relTiny_ge' (b : Build) (n : ℕ) {R S v : ℝ} (hR : 0 ≤ R) (h : 0.9999 * S - 20 * η ≤ R) (hS : 10 / 2 ^ 106 ≤ S) :
    0.999 * (S * |v|) + 990 * η ≤ b.rnd (b.prod n |v| R + 1 / 2 ^ 500) := by
  have hη := η_pos
  have v₀ := abs_nonneg v
  have a := relTiny_ge b n v₀ hR
  have h₁ := η_le_200
  have c : 0.9998 * S ≤ R := by norm_num at h₁ hS; linarith
  have c' : |v| * (0.9998 * S) ≤ |v| * R := by gcongr
  have : 0 ≤ S * |v| := by have : 0 ≤ S := le_trans (by positivity) hS
                           positivity
  linarith

theorem ddPowBound_ge (b : Build) {er lb rb re v y e S : ℝ} (er₀ : 0 ≤ er) (lb₀ : 0 ≤ lb) (rb₀ : 0 ≤ rb) (re₀ : 0 ≤ re)
    (hS : 10 / 2 ^ 106 ≤ S) (h : S ≤ 1.00005 * (er + |e| * lb + 8 / 2 ^ 106 * |y| + rb * |e| + re * |y|) + 2 * η) :
    0.999 * (S * |v|) + 990 * η ≤ b.ddPowBound er lb rb re v y e := by
  have hη := η_pos
  have hU := U_val
  have e₀ := abs_nonneg e
  have y₀ := abs_nonneg y
  unfold Machine.ddPowBound
  dsimp only
  have el : 0 ≤ |e| * lb := by positivity
  have a₀ := rnd_ge b el
  have b₀ := b.rnd_nonneg el
  set k := b.rnd (|e| * lb)
  obtain ⟨a₁, b₁⟩ := rel_step b 60 er₀ b₀ (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 40)
  set s₁ := b.rnd (er + b.prod 60 k (1 + 1 / 2 ^ 40))
  obtain ⟨a₂, b₂⟩ := rel_step b 61 b₁ (by positivity : (0 : ℝ) ≤ 8 / 2 ^ 106) y₀
  set s₂ := b.rnd (s₁ + b.prod 61 (8 / 2 ^ 106) |y|)
  obtain ⟨a₃, b₃⟩ := rel_step b 62 b₂ rb₀ e₀
  set s₃ := b.rnd (s₂ + b.prod 62 rb |e|)
  obtain ⟨a₄, b₄⟩ := rel_step b 63 b₃ re₀ y₀
  refine relTiny_ge' b 64 b₄ (le_trans ?_ a₄) hS
  have q₁ : 0 ≤ 8 / 2 ^ 106 * |y| := by positivity
  have q₂ : 0 ≤ rb * |e| := by positivity
  have q₃ : 0 ≤ re * |y| := by positivity
  have k₁ : k ≤ k * (1 + 1 / 2 ^ 40) := le_mul_of_one_le_right b₀ (by norm_num)
  rw [hU] at a₀
  linarith

/-! ## The two attempts -/

/-- The exponent, the value and the bound of an attempt of pow, at the pairs that it reads. -/
noncomputable def ddPowLog (b : Build) (X : DD ℝ) (full : Bool) : DD ℝ := if full then b.fullLog X else b.leanLog X
noncomputable def ddPowY (b : Build) (X E : DD ℝ) (full : Bool) : DD ℝ := b.ddMul (ddPowLog b X full) E
noncomputable def ddPowValue (b : Build) (X E : DD ℝ) (full : Bool) : DD ℝ :=
  if full then b.fullExp (ddPowY b X E full) else b.leanExp (ddPowY b X E full)
noncomputable def ddPowAttemptBound (b : Build) (es : DdExpSize) (ls : DdLogSize) (rb re : ℝ) (X E : DD ℝ) (full : Bool) : ℝ :=
  b.ddPowBound (b.ddExpRel (es.Rel full) (es.Red full) (ddPowY b X E full).hi)
    (b.ddLogBound (ls.Abs full) (ls.Per full) (ddPowLog b X full).hi) rb re (ddPowValue b X E full).hi (ddPowY b X E full).hi E.hi

/-- `exp_rel` as the code rounds it. -/
theorem ddExpRel_ge (b : Build) (es : DdExpSize) (full : Bool) {x : ℝ} (hR : 0 ≤ es.Red full) (hA : 0 ≤ es.Rel full) :
    0.99999 * es.rel full x - 3 * η ≤ b.ddExpRel (es.Rel full) (es.Red full) x
      ∧ 0 ≤ b.ddExpRel (es.Rel full) (es.Red full) x := by
  have hη := η_pos
  unfold Machine.ddExpRel DdExpSize.rel
  have M₀ : 0 ≤ max 1 |x| := le_trans zero_le_one (le_max_left _ _)
  split_ifs with h
  · rw [h, zero_mul, add_zero]; exact ⟨by linarith, hA⟩
  · obtain ⟨a₁, a₂⟩ := rel_step b 31 hA hR M₀
    have : 0 ≤ es.Red full * max 1 |x| := by positivity
    exact ⟨by linarith, a₂⟩

/-- e^Y against e^T where the double-double tier has K of them already. -/
theorem ddExp_total {V hi K M Y T : ℝ} (hv : |V| ≤ 1.001 * hi) (h₀ : 2 ^ (-1015 : ℤ) ≤ hi) (K₁ : K ≤ 1e-3)
    (h₁ : |V - exp Y| ≤ 1.0101 * K * hi + η) (h₂ : |Y - T| ≤ M) (M₁ : M ≤ 1 / 500) :
    |V - exp T| ≤ 1.0101 * (K * hi) + 1.0053 * (M * hi) + η := by
  have hη := η_pos
  have M₀ := (abs_nonneg _).trans h₂
  have hp : 0 < hi := lt_of_lt_of_le (by positivity) h₀
  have ηv : η ≤ 1e-9 * hi := by
    have e : η * 2 ^ 60 = 2 ^ (-1015 : ℤ) := by
      unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [← e] at h₀
    norm_num at h₀; linarith
  have eY : exp Y ≤ 1.0031 * hi := by
    have a := (abs_le.1 h₁).1
    have c : K * hi ≤ 1e-3 * hi := by gcongr
    linarith [le_abs_self V]
  have m := exp_sub_one_le_500 (d := T - Y) (by rw [abs_sub_comm]; exact h₂.trans M₁)
  have e : exp Y - exp T = -(exp Y * (exp (T - Y) - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
  have a : |exp Y - exp T| ≤ (1.0031 * hi) * (1.002 * M) := by
    rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
    gcongr; exact m.trans (by gcongr; rw [abs_sub_comm]; exact h₂)
  have Mh : 0 ≤ M * hi := by positivity
  calc |V - exp T| = |(V - exp Y) + (exp Y - exp T)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **pow's double-double attempts keep their bound** where they answer: |y| ≤ 700. -/
theorem ddPow_result (b : Build) (es : DdExpSize) (ls : DdLogSize) {full : Bool} (top : ls.Abs full ≤ 1 / 2 ^ 74 ∧ ls.Per full ≤ 1 / 2 ^ 100)
    {x e : ℚ} (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64) (he : |(e : ℝ)| ≤ 2 ^ 62)
    {rdB rdE : DdReading} (hB : rdB.Fits x) (hE : rdE.Fits e) (hy : |(ddPowY b (b.ddRead x rdB) (b.ddRead e rdE) full).hi| ≤ 700) :
    DdResult (ddPowValue b (b.ddRead x rdB) (b.ddRead e rdE) full)
      (ddPowAttemptBound b es ls rdB.rel rdE.rel (b.ddRead x rdB) (b.ddRead e rdE) full) (exp (e * log x))
    ∧ |(e : ℝ) * log x| ≤ 702 := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b hB
  obtain ⟨t₁, t₂, t₃⟩ := ddRead_near b hE
  have hU := U_val
  have hη := η_pos
  have ηs := η_le_200
  have x₀ : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₃
  set X := b.ddRead (x : ℝ) rdB with hX
  set E := b.ddRead (e : ℝ) rdE with hE'
  -- what is read of the base, against it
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
  have lo : 1 / 2 ^ 100 ≤ X.hi := le_trans (by norm_num) ((mul_le_mul_of_nonneg_left x₃ (by norm_num)).trans X₁)
  have hi : X.hi ≤ 2 ^ 100 := X₂.trans ((mul_le_mul_of_nonneg_left x₄ (by norm_num)).trans (by norm_num))
  have X₀ : 0 < X.hi := by linarith
  -- and of the exponent
  have rb₀ : (0 : ℝ) ≤ rdB.rel ∧ (rdB.rel : ℝ) ≤ 1 / 2 ^ 100 := by
    rcases rdB.rel_cases with h | h <;> rw [h] <;> constructor <;> norm_num
  have re₀ : (0 : ℝ) ≤ rdE.rel ∧ (rdE.rel : ℝ) ≤ 1 / 2 ^ 100 := by
    rcases rdE.rel_cases with h | h <;> rw [h] <;> constructor <;> norm_num
  generalize ((rdB.rel : ℚ) : ℝ) = rb at *
  generalize ((rdE.rel : ℚ) : ℝ) = re at *
  have Ev : |E.hi| ≤ 1.00001 * |E.val| ∧ |E.val| ≤ 1.00001 * |E.hi| := by
    have h₁ := t₁.hi_le; have h₂ := t₁.val_le
    rw [hU] at h₁ h₂; constructor <;> linarith [abs_nonneg E.hi, abs_nonneg E.val]
  have E₁ : |E.hi| ≤ 2 ^ 63 := by
    have : |E.val| ≤ |(e : ℝ)| + |E.val - e| := by
      calc |E.val| = |(e : ℝ) + (E.val - e)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    norm_num at t₃ he ⊢; linarith [Ev.1]
  -- the log, the product and the power
  obtain ⟨A₀, P₀⟩ := ls.nonneg full
  obtain ⟨k₁, k₂⟩ := ddLog_near b ls r₁ lo hi full
  change (ddPowLog b X full).Ok at k₁
  change |(ddPowLog b X full).val - _| ≤ _ + _ * |(ddPowLog b X full).hi| at k₂
  obtain ⟨o, y₁, y₂, y₃⟩ := ddExponent_err b k₁ t₁ k₂
  change (ddPowY b X E full).Ok at o
  change |(ddPowY b X E full).val - _| ≤ _ * |(ddPowY b X E full).hi| + _ + _ at y₁
  change _ ≤ _ * |(ddPowY b X E full).hi| + _ + _ at y₂
  change _ ≤ _ * |(ddPowY b X E full).hi| + _ at y₃
  obtain ⟨n₁, n₂, n₃, Red₀, K₀, K₁, Rel₀⟩ := ddExp_near b es o (hy.trans (by norm_num)) full
  change (ddPowValue b X E full).Ok at n₁
  change _ ≤ (ddPowValue b X E full).hi at n₂
  change |(ddPowValue b X E full).val - _| ≤ _ * (ddPowValue b X E full).hi + η at n₃
  obtain ⟨e₁, e₂⟩ := ddExpRel_ge b es full (x := (ddPowY b X E full).hi) Red₀ Rel₀
  unfold ddPowAttemptBound
  set l := ddPowLog b X full
  set Y := ddPowY b X E full
  set V := ddPowValue b X E full
  set K := es.rel full Y.hi
  set A := ls.Abs full
  set Q := ls.Per full
  have L₀ := abs_nonneg Y.hi
  have E₀ := abs_nonneg E.hi
  have Ql : 0 ≤ Q * |l.hi| := by positivity
  have A₀' : 0 ≤ A := le_trans (by positivity) A₀
  set δ := A + Q * |l.hi| with hδ
  have D₀ : 0 ≤ |E.hi| * δ := by positivity
  -- the exponent's error
  have Xe : |X.hi| ≤ 1.00001 * X.val := by rw [abs_of_pos X₀]; linarith
  have mv := powInput_move (x' := X.val) (e' := E.val) x₀ Xv (rb := 1.00001 * rb) (re := 1.00001 * re)
    (r₂.trans (by calc rb * |X.hi| ≤ rb * (1.00001 * X.val) := by gcongr; exact rb₀.1
                    _ = _ := by ring))
    (t₂.trans (by calc re * |E.hi| ≤ re * (1.00001 * |E.val|) := by gcongr; exacts [re₀.1, Ev.1]
                    _ = _ := by ring))
    (by linarith [rb₀.1]) (by have := rb₀.2; norm_num at this ⊢; linarith) (by linarith [re₀.1])
    (by have := re₀.2; norm_num at this ⊢; linarith)
  have rbE : rb * |E.val| ≤ 1.00001 * (rb * |E.hi|) := by
    calc rb * |E.val| ≤ rb * (1.00001 * |E.hi|) := by gcongr; exacts [rb₀.1, Ev.2]
      _ = _ := by ring
  have reZ : re * |E.val * log X.val| ≤ 1.0001 * (re * |Y.hi|) + 1e-20 * (|E.hi| * δ) + η := by
    calc _ ≤ re * (1.0001 * |Y.hi| + 1.0001 * (|E.hi| * δ) + 20 * η) := by gcongr; exact re₀.1
      _ = 1.0001 * (re * |Y.hi|) + re * (1.0001 * (|E.hi| * δ) + 20 * η) := by ring
      _ ≤ 1.0001 * (re * |Y.hi|) + 1 / 2 ^ 100 * (1.0001 * (|E.hi| * δ) + 20 * η) := by gcongr; exact re₀.2
      _ ≤ _ := by norm_num; linarith
  have i₁ : 0 ≤ rb * |E.hi| := mul_nonneg rb₀.1 E₀
  have i₂ : 0 ≤ re * |Y.hi| := mul_nonneg re₀.1 L₀
  set J := |E.hi| * δ + 8 / 2 ^ 106 * |Y.hi| + rb * |E.hi| + re * |Y.hi| with hJ
  have J₀ : 0 ≤ J := by positivity
  have YT : |Y.val - e * log x| ≤ 1.01 * J + 25 * η := by
    calc _ = |(Y.val - E.val * log X.val) + (E.val * log X.val - e * log x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [UU_val] at y₁; rw [hJ]; linarith
  have Dδ : |E.hi| * δ ≤ 1 / 1900 := by
    have e : |E.hi| * δ = |E.hi| * A + Q * (|l.hi| * |E.hi|) := by rw [hδ]; ring
    have a₁ : |E.hi| * A ≤ 2 ^ 63 * (1 / 2 ^ 74) := by gcongr; exact top.1
    have a₂ : Q * (|l.hi| * |E.hi|) ≤ 1 / 2 ^ 100 * (1.0001 * 700 + 9 * η) := by
      refine mul_le_mul top.2 (y₃.trans (by linarith)) (by positivity) (by positivity)
    rw [e]; norm_num at a₁ a₂ ηs ⊢; linarith
  have J₁ : 1.01 * J + 25 * η ≤ 1 / 500 := by
    have a₁ : rb * |E.hi| ≤ 1 / 2 ^ 100 * 2 ^ 63 := mul_le_mul rb₀.2 E₁ E₀ (by positivity)
    have a₂ : re * |Y.hi| ≤ 1 / 2 ^ 100 * 700 := mul_le_mul re₀.2 hy L₀ (by positivity)
    rw [hJ]; norm_num at a₁ a₂ ηs ⊢; linarith
  have V₀ : 0 < V.hi := lt_of_lt_of_le (by positivity) n₂
  have Va : |V.hi| = V.hi := abs_of_pos V₀
  have total := ddExp_total (by have := n₁.val_le; rw [Va, hU] at this; linarith) n₂ K₁ n₃ YT J₁
  -- the bound
  have lb : 0.99999 * δ ≤ b.ddLogBound A Q l.hi := by
    unfold Machine.ddLogBound
    obtain ⟨a, -⟩ := rel_step b 41 A₀' P₀ (abs_nonneg l.hi)
    norm_num at A₀ ηs a ⊢; linarith
  have lb₀ : 0 ≤ b.ddLogBound A Q l.hi := le_trans (by positivity) lb
  have Elb : |E.hi| * (0.99999 * δ) ≤ |E.hi| * b.ddLogBound A Q l.hi := by gcongr
  have KJ : 10 / 2 ^ 106 ≤ K + J := by norm_num at K₀ ⊢; linarith
  have ηK : 1000 * η ≤ 1e-6 * K := by norm_num at K₀ ηs ⊢; linarith
  have g := ddPowBound_ge b (v := V.hi) (y := Y.hi) (e := E.hi) (S := K + J) e₂ lb₀ rb₀.1 re₀.1 KJ (by rw [hJ]; linarith)
  rw [Va] at g
  have Kv : 0 ≤ K * V.hi := mul_nonneg (le_trans (by positivity) K₀) V₀.le
  have Jv : 0 ≤ J * V.hi := by positivity
  have ηv : 1000 * η * V.hi ≤ 1e-6 * K * V.hi := by gcongr
  refine ⟨⟨n₁, by linarith, total.trans (by linarith)⟩, ?_⟩
  have yv := o.val_le
  calc |(e : ℝ) * log x| = |Y.val - (Y.val - e * log x)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by rw [hU] at yv; linarith

/-! ## pow_base -/

noncomputable def ddPowBaseY (b : Build) (X L : DD ℝ) : DD ℝ := b.ddMul X L
noncomputable def ddPowBaseValue (b : Build) (X L : DD ℝ) (full : Bool) : DD ℝ :=
  if full then b.fullExp (ddPowBaseY b X L) else b.leanExp (ddPowBaseY b X L)
noncomputable def ddPowBaseAttemptBound (b : Build) (es : DdExpSize) (rel : ℝ) (X L : DD ℝ) (full : Bool) : ℝ :=
  b.ddPowBaseBound (b.ddExpRel (es.Rel full) (es.Red full) (ddPowBaseY b X L).hi) (12 / 2 ^ 106 + rel)
    (ddPowBaseValue b X L full).hi (ddPowBaseY b X L).hi

theorem ddPowBase_result (b : Build) (es : DdExpSize) (full : Bool) {x : ℚ} {rd : DdReading}
    (hrd : rd.Fits x) {L : DD ℝ} (ol : L.Ok) {ℓ : ℝ} (lB : |L.val - ℓ| ≤ 3 * U ^ 2 * |ℓ|)
    (hy : |(ddPowBaseY b (b.ddRead x rd) L).hi| ≤ 700) :
    DdResult (ddPowBaseValue b (b.ddRead x rd) L full) (ddPowBaseAttemptBound b es rd.rel (b.ddRead x rd) L full)
      (exp (x * ℓ)) := by
  obtain ⟨r₁, r₂, -⟩ := ddRead_near b hrd
  have hU := U_val
  have hη := η_pos
  have ηs := η_le_200
  set X := b.ddRead (x : ℝ) rd
  have re₀ : (0 : ℝ) ≤ rd.rel ∧ (rd.rel : ℝ) ≤ 1 / 2 ^ 100 := by
    rcases rd.rel_cases with h | h <;> rw [h] <;> constructor <;> norm_num
  generalize ((rd.rel : ℚ) : ℝ) = re at *
  obtain ⟨o, y₁, y₂, y₃⟩ := ddExponent_err b r₁ ol r₂
  change (ddPowBaseY b X L).Ok at o
  change |(ddPowBaseY b X L).val - _| ≤ _ * |(ddPowBaseY b X L).hi| + _ + _ at y₁
  change _ ≤ _ * |(ddPowBaseY b X L).hi| + _ + _ at y₂
  change _ ≤ _ * |(ddPowBaseY b X L).hi| + _ at y₃
  obtain ⟨n₁, n₂, n₃, Red₀, K₀, K₁, Rel₀⟩ := ddExp_near b es o (hy.trans (by norm_num)) full
  change (ddPowBaseValue b X L full).Ok at n₁
  change _ ≤ (ddPowBaseValue b X L full).hi at n₂
  change |(ddPowBaseValue b X L full).val - _| ≤ _ * (ddPowBaseValue b X L full).hi + η at n₃
  obtain ⟨e₁, e₂⟩ := ddExpRel_ge b es full (x := (ddPowBaseY b X L).hi) Red₀ Rel₀
  unfold ddPowBaseAttemptBound
  set Y := ddPowBaseY b X L
  set V := ddPowBaseValue b X L full
  set K := es.rel full Y.hi
  have L₀ := abs_nonneg Y.hi
  have i₂ : 0 ≤ re * |Y.hi| := mul_nonneg re₀.1 L₀
  have D : |L.hi| * (re * |X.hi|) ≤ 1.0001 * (re * |Y.hi|) + η := by
    calc _ = re * (|X.hi| * |L.hi|) := by ring
      _ ≤ re * (1.0001 * |Y.hi| + 9 * η) := by gcongr; exact re₀.1
      _ = 1.0001 * (re * |Y.hi|) + re * (9 * η) := by ring
      _ ≤ 1.0001 * (re * |Y.hi|) + 1 / 2 ^ 100 * (9 * η) := by gcongr; exact re₀.2
      _ ≤ _ := by norm_num; linarith
  -- ln Base's own error
  have t : |L.val * x - x * ℓ| ≤ 3.01 * (U * U) * |Y.hi| + 1e-3 * η := by
    have a : |L.val * x - x * ℓ| ≤ 3 * U ^ 2 * |(x : ℝ) * ℓ| := by
      calc _ = |(x : ℝ)| * |L.val - ℓ| := by rw [← abs_mul]; congr 1; ring
        _ ≤ |(x : ℝ)| * (3 * U ^ 2 * |ℓ|) := by gcongr
        _ = _ := by rw [abs_mul]; ring
    have c : |(x : ℝ) * ℓ| ≤ |L.val * x| + |L.val * x - x * ℓ| := by
      calc |(x : ℝ) * ℓ| = |L.val * x - (L.val * x - x * ℓ)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have reY : re * |Y.hi| ≤ 1 / 2 ^ 100 * |Y.hi| := by gcongr; exact re₀.2
    have P₀ := abs_nonneg ((x : ℝ) * ℓ)
    generalize (x : ℝ) * ℓ = P at *
    rw [hU] at a ⊢; norm_num at a reY ⊢; linarith
  set J := (12 / 2 ^ 106 + re) * |Y.hi| with hJ
  have J₀ : 0 ≤ J := by have := re₀.1; positivity
  have YT : |Y.val - x * ℓ| ≤ 1.01 * J + 25 * η := by
    calc _ = |(Y.val - L.val * x) + (L.val * x - x * ℓ)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [UU_val] at y₁ t; rw [hJ]; linarith
  have J₁ : 1.01 * J + 25 * η ≤ 1 / 500 := by
    have : J ≤ (12 / 2 ^ 106 + 1 / 2 ^ 100) * 700 := by rw [hJ]; gcongr; exact re₀.2
    norm_num at this ηs ⊢; linarith
  have V₀ : 0 < V.hi := lt_of_lt_of_le (by positivity) n₂
  have Va : |V.hi| = V.hi := abs_of_pos V₀
  have total := ddExp_total (by have := n₁.val_le; rw [Va, hU] at this; linarith) n₂ K₁ n₃ YT J₁
  -- the bound
  have g : 0.999 * ((K + J) * |V.hi|) + 990 * η
      ≤ b.ddPowBaseBound (b.ddExpRel (es.Rel full) (es.Red full) Y.hi) (12 / 2 ^ 106 + re) V.hi Y.hi := by
    unfold Machine.ddPowBaseBound
    obtain ⟨a₁, a₂⟩ := rel_step b 65 e₂ (by have := re₀.1; positivity : 0 ≤ 12 / 2 ^ 106 + re) L₀
    exact relTiny_ge' b 66 a₂ (by rw [← hJ] at a₁; linarith) (by norm_num at K₀ ⊢; linarith)
  rw [Va] at g
  have Kv : 0 ≤ K * V.hi := mul_nonneg (le_trans (by positivity) K₀) V₀.le
  have Jv : 0 ≤ J * V.hi := by positivity
  have ηK : 1000 * η ≤ 1e-6 * K := by norm_num at K₀ ηs ⊢; linarith
  have ηv : 1000 * η * V.hi ≤ 1e-6 * K * V.hi := by gcongr
  exact ⟨n₁, by linarith, total.trans (by linarith)⟩

end Libq
