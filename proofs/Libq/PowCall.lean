module

public import Libq.PowDD
public import Libq.QuickPow
public import Libq.PowCore

/-!
# pow and pow_base store the same result in every build

Calls of `math::pow` for a positive base and of `math::pow_base`, with the kernels of both tiers and the integer path: no
open hypothesis. No tier answers where |e·ln b| is past 1024; then every build takes the integer path.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The integer path under the tiers -/

/-- Two positive values below a quarter of a notch round to the same index. -/
theorem round_small {o : Out} {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂) (s₁ : y₁ * o.factor ≤ 1 / 4) (s₂ : y₂ * o.factor ≤ 1 / 4) :
    round o.mode (o.index y₁) = round o.mode (o.index y₂) := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  rw [o.index_eq, o.index_eq]
  have p₁ := mul_pos h₁ f₀
  have p₂ := mul_pos h₂ f₀
  by_cases hm : o.mode.isNearest = true
  · rw [round_near hm (j := 0) (by rw [abs_lt]; push_cast; constructor <;> linarith),
      round_near hm (j := 0) (by rw [abs_lt]; push_cast; constructor <;> linarith)]
  · have hm' : o.mode.isNearest = false := by simpa using hm
    rw [round_inside hm' (j := 0) (by push_cast; exact p₁) (by push_cast; linarith),
      round_inside hm' (j := 0) (by push_cast; exact p₂) (by push_cast; linarith)]

/-- The last precision of `evaluate` is at least 4W. -/
theorem precisions_last (W extra : ℕ) : ∃ V, (precisions W extra).getLast? = some V ∧ 4 * W ≤ V ∧ V ∈ precisions W extra := by
  unfold precisions
  split_ifs with h
  · exact ⟨W + min extra 2048, by simp, h.le, by simp⟩
  · exact ⟨4 * W, by simp, le_rfl, by simp⟩

/-- A value within its error at 4W bits or more, against the result. -/
theorem powCase_narrow {KMax W V : ℕ} (hW : 16 ≤ W) (hV : 4 * W ≤ V) (hK : KMax ≤ 2048) {a : Approx} {y : ℝ} (y₀ : 0 < y)
    (h₂ : a.error ≤ 58 + 2 * (V + 12 + KMax)) (h₄ : 2 ^ (-a.scale) ≤ 1.5 * 2 ^ (-((V + 12 + KMax : ℕ) : ℤ)) * y) :
    2 * (a.error : ℝ) * 2 ^ (-a.scale) ≤ 2 ^ (-((KMax + W + 46 : ℕ) : ℤ)) * y := by
  obtain ⟨D, rfl⟩ : ∃ D, V = W + D := ⟨V - W, by omega⟩
  have grow : ∀ n : ℕ, 48 ≤ n → 3 * (58 + 2 * (2 * n + 12 + 2048)) ≤ 2 ^ (n - 34) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [show n + 1 - 34 = n - 34 + 1 by omega, Nat.pow_succ]; linarith
  have e₁ : 3 * a.error ≤ 2 ^ (D - 34) := by have := grow D (by omega); omega
  have e₂ : 3 * (a.error : ℝ) ≤ 2 ^ (D - 34) := by exact_mod_cast e₁
  have ex : (2 : ℝ) ^ (D - 34) * 2 ^ (-((W + D + 12 + KMax : ℕ) : ℤ)) = 2 ^ (-((KMax + W + 46 : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; omega
  calc _ ≤ 2 * (a.error : ℝ) * (1.5 * 2 ^ (-((W + D + 12 + KMax : ℕ) : ℤ)) * y) := by gcongr
    _ = 3 * (a.error : ℝ) * (2 ^ (-((W + D + 12 + KMax : ℕ) : ℤ)) * y) := by ring
    _ ≤ 2 ^ (D - 34) * (2 ^ (-((W + D + 12 + KMax : ℕ) : ℤ)) * y) := by gcongr
    _ = _ := by rw [← mul_assoc, ex]

/-- **Determinism** from kernels that hold where they answer, and an integer path of the three cases; `more` as in
`every_tier_and`. -/
theorem powLike_determinism {c : Call} {o : Out} {run : ℕ → Approx} {KMax W extra : ℕ} {quick : ℕ → Quick}
    (hs : c.steps = steps run quick (precisions W extra)) (y₀ : 0 < c.y) (hW : 16 ≤ W) (hKM : KMax ≤ 2048)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9)) (cases : ∀ V ∈ precisions W extra, PowCase KMax V (run V) c.y)
    (exact_eq : ∀ r, c.exact = some r → c.y = r) (hK : o.policy = .wrap → c.y < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (ho : dbl = true → o.Small) {value bound : Build → ℝ} {pole : Build → Prop}
    (double : dbl = true → ∀ (b : Build) (j : ℤ), ¬pole b → b.fpDecide o (value b) (bound b) = some j →
      KernelResult (value b) (bound b) c.y)
    {dd : Bool} {lo hi margin : ℝ} (hd : dd = true → DdConsts o lo hi margin) {ddv : Build → Bool → DD ℝ}
    {ddb : Build → Bool → ℝ} {far : Build → Bool → Prop}
    (ddk : dd = true → ∀ b full, ¬far b full → DdResult (ddv b full) (ddb b full) c.y)
    {more : Build → Stored → Prop} (hm : c.Narrow o → ∀ b s, more b s → ∃ a : Attempt, a.Proved o c.y
      ∧ (c.exact = none → o.Resolves c.steps c.y) ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬pole b ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬far b full ∧ b.ddAnswer o false lo hi margin (ddv b full) (ddb b full) = some s)
      ∨ more b s)
    (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  obtain ⟨V, last, hV, mem⟩ := precisions_last W extra
  have step : (⟨run V, (quick V).quick, (quick V).K, (quick V).Q, (quick V).shift, false⟩ : Step) ∈ c.steps := by
    rw [hs]; exact List.mem_map.2 ⟨V, mem, rfl⟩
  -- below the scale: far below a notch
  have tiny : (2 : ℝ) ^ (-((V + 12 + KMax : ℕ) + 2 : ℤ)) * o.factor ≤ 1 / 2 ^ 60 := by
    calc _ ≤ (2 : ℝ) ^ (-((V + 12 + KMax : ℕ) + 2 : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
      _ = 2 ^ (-((V + 12 + KMax : ℕ) + 2 : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num)]
      _ ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      _ = _ := by rw [zpow_neg, one_div]; rfl
  -- some precision decides, or leaves far less than the double-double tier's margin
  have narrow : c.Narrow o := by
    refine ⟨_, step, rfl, ?_⟩
    rcases cases V mem with ⟨h, -⟩ | ⟨h, p⟩ | ⟨h₁, h₂, h₃, h₅, h₄⟩
    · exact .inl (by rw [h]; simp [Out.decide])
    · refine .inr ⟨by rw [h]; exact below_holds y₀ p, by rw [h]; norm_num, ?_⟩
      rw [h]
      dsimp only
      calc _ = 2 * ((2 : ℝ) ^ (-((V + 12 + KMax : ℕ) + 2 : ℤ)) * o.factor) := by push_cast; ring
        _ ≤ 2 * (1 / 2 ^ 60) := by gcongr
        _ ≤ _ := by rw [U_val]; norm_num
    · refine .inr ⟨h₁, h₃, ?_⟩
      calc _ ≤ (2 : ℝ) ^ (-((KMax + W + 46 : ℕ) : ℤ)) * 2 ^ (KMax + 1) * 2 ^ ((W : ℤ) - 9) := by
            refine mul_le_mul ((powCase_narrow hW hV hKM y₀ h₂ h₄).trans ?_) hf' f₀.le (by positivity); gcongr
        _ = 2 ^ (-54 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
        _ ≤ _ := by rw [U_val]; norm_num
  refine every_tier_and (inRange := false) (by simp) exact_eq (fun s h j hj => ?_) ho (value := value) (bound := bound) (pole := pole)
    (fun hb b j np hj => ⟨double hb b j np hj, fun _ => ?_⟩) hd (ddv := ddv) (ddb := ddb) (far := far)
    (fun hb b full np => ⟨ddk hb b full np, fun _ => narrow⟩) (hm narrow) hf b₁ b₂
  · -- what a precision decides is right
    rw [hs] at h
    simp only [steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    have holds : (run V).Holds c.y → o.store j = o.correct c.y := fun h => by
      refine o.settle_sound ?_ h hj; exact hq V
    rcases cases V hV with ⟨h, p⟩ | ⟨h, p⟩ | ⟨h, -⟩
    · have : o.exactIndex 1 (-(KMax + 2 : ℤ)) = j := by simpa [Out.settle, Out.decide, h] using hj
      rw [← this]; exact standIn_store hK hK' p
    · exact holds (by rw [h]; exact below_holds y₀ p)
    · exact holds h
  · -- after the double tier
    obtain ⟨k₁, k₂, k₃, k₄⟩ := double hb b j np hj
    rcases cases V mem with ⟨h, -⟩ | ⟨h, p⟩ | ⟨h₁, h₂, h₃, -, h₄⟩
    · exact .inl ⟨_, step, rfl, by rw [h]; simp [Out.decide]⟩
    · right
      have g : o.guess c.steps = o.exactIndex 1 ((V + 12 + KMax : ℕ) + 2) := by
        unfold Out.guess
        rw [hs, steps, List.getLast?_map, last]
        dsimp only [Option.map_some]
        rw [h]
      rw [g, o.exactIndex_eq]
      unfold Out.correct
      rw [round_small (y₂ := c.y) (by positivity) y₀ ?_ ?_]
      · rw [Int.cast_one, one_mul]; exact tiny.trans (by norm_num)
      · exact (mul_le_mul_of_nonneg_right p f₀.le).trans (tiny.trans (by norm_num))
    · refine .inl ⟨_, step, rfl, decide_of_fp b (ho hb) k₁ k₂ k₃ k₄ hj h₁ h₃ ?_⟩
      refine (powCase_narrow hW hV hKM y₀ h₂ h₄).trans ?_
      have B₀ : 0 < bound b := lt_of_lt_of_le (by positivity) k₂
      have near : c.y ≤ |value b| + 1.2 * bound b := by
        have := (abs_le.1 k₄).1; linarith [le_abs_self (value b)]
      have : U * c.y ≤ 1.01 * bound b := by
        have : U * c.y ≤ U * (|value b| + 1.2 * bound b) := by have := U_pos; gcongr
        rw [U_val] at *; linarith
      have p : (2 : ℝ) ^ (-((KMax + W + 46 : ℕ) : ℤ)) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc _ ≤ (2 : ℝ) ^ (-60 : ℤ) * c.y := by gcongr
        _ ≤ _ := by rw [U_val] at this; norm_num at this ⊢; linarith

/-- Where no tier answers, every build takes the integer path, or its table. -/
theorem untiered {c : Call} {o : Out} {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → ∃ n, c.tableEntry o n = some s) (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  have all : ∀ b, c.result o fast b = c.integerPath o := fun b => by
    unfold Call.result
    split_ifs
    · cases h : fast b with
      | none => rfl
      | some s => obtain ⟨n, hn⟩ := hf b s h; exact c.tableEntry_eq o hn
    · rfl
  rw [all, all]

/-! ## pow -/

/-- `input_rel`. -/
def Reading.rel : Reading → ℚ
  | .exact => 0
  | .index _ _ _ => 1 / 2 ^ 50

theorem reading_near (b : Build) {x : ℚ} {rd : Reading} (h : rd.Fits x) : IsDouble (rd.double b x)
    ∧ |rd.double b x - x| ≤ ((rd.rel : ℚ) : ℝ) * |rd.double b x| ∧ 0 ≤ ((rd.rel : ℚ) : ℝ) ∧ ((rd.rel : ℚ) : ℝ) ≤ 1 / 2 ^ 50 := by
  cases rd with
  | exact => exact ⟨h, by simp [Reading.double, Reading.rel], by simp [Reading.rel], by simp [Reading.rel]⟩
  | index p q j =>
    obtain ⟨p₀, q₀, -, q₁, e⟩ := h
    have near := inputDouble_err b p₀ q₀ q₁ j
    have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
    rw [← e'] at near
    have r : ((Reading.rel (.index p q j) : ℚ) : ℝ) = 1 / 2 ^ 50 := by rw [Reading.rel]; push_cast; rfl
    rw [r]
    exact ⟨b.rnd_double _, near, by positivity, le_rfl⟩

/-- The call `pow(x, e)` for `x > 0`, with an exponent below `2^Mag`, inputs of `bits` and `bitsE` bits, and `PL` limbs for
an exact power. `KMax` bounds the output (`pow_out_kmax`). -/
noncomputable def powCall (x e : ℚ) (Mag bits bitsE KMax PL W : ℕ) (quick : ℕ → Quick) : Call where
  y := (x : ℝ) ^ (e : ℝ)
  exact := exactPow PL x e
  steps := steps (powCore Mag KMax bits x e) quick (precisions W (bitsE + bits))

/-- `pow_k::pow`'s exponent, and the value and the bound of `fp_attempt_pow`. -/
noncomputable def powY (b : Build) (size : PowSize) (x e : ℚ) (rdB rdE : Reading) : ℝ :=
  (b.powExponent size.fine size.M (rdB.double b x) (rdE.double b e)).1
noncomputable def powFpValue (b : Build) (size : PowSize) (x e : ℚ) (rdB rdE : Reading) : ℝ :=
  b.powValue size.fine size.N size.M (rdB.double b x) (rdE.double b e)
noncomputable def powFpBound (b : Build) (size : PowSize) (x e : ℚ) (rdB rdE : Reading) : ℝ :=
  b.powInputs rdB.rel rdE.rel (b.powBound size.ERel size.YRel (powFpValue b size x e rdB rdE) (powY b size x e rdB rdE))
    (powFpValue b size x e rdB rdE) (powY b size x e rdB rdE) (rdE.double b e)

theorem powFp_result (b : Build) (size : PowSize) {x e : ℚ} (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64)
    (he : |(e : ℝ)| ≤ 2 ^ 64) {rdB rdE : Reading} (hB : rdB.Fits x) (hE : rdE.Fits e) (gate : rdB = .exact ∨ |(e : ℝ)| ≤ 2 ^ 40)
    (hy : |powY b size x e rdB rdE| ≤ 745) :
    KernelResult (powFpValue b size x e rdB rdE) (powFpBound b size x e rdB rdE) (exp (e * log x)) ∧ |(e : ℝ) * log x| ≤ 747 := by
  have x₀ : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₃
  obtain ⟨d₁, n₁, b₀, b₁⟩ := reading_near b hB
  obtain ⟨d₂, n₂, r₀, r₁⟩ := reading_near b hE
  have g : ((rdB.rel : ℚ) : ℝ) = 0 ∨ |(e : ℝ)| ≤ 2 ^ 40 := gate.imp_left fun h => by rw [h]; simp [Reading.rel]
  unfold powFpValue powFpBound
  unfold powY at hy ⊢
  set X := rdB.double b x
  set E := rdE.double b e
  generalize ((rdB.rel : ℚ) : ℝ) = rb at *
  generalize ((rdE.rel : ℚ) : ℝ) = re at *
  have relB : rb * |X| ≤ 1 / 2 ^ 50 * |X| := by gcongr
  have relE : re * |E| ≤ 1 / 2 ^ 50 * |E| := by gcongr
  have X₀ : 0 < X := by
    by_contra hc
    push Not at hc
    rw [abs_of_nonpos hc] at n₁ relB
    have := (abs_le.1 n₁).1
    norm_num at relB; linarith
  rw [abs_of_pos X₀] at n₁ relB
  have Xn := abs_le.1 n₁
  have E₁ : |E| ≤ 1.0001 * |(e : ℝ)| := by
    have : |E| ≤ |(e : ℝ)| + |E - e| := by
      calc |E| = |(e : ℝ) + (E - e)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    norm_num at relE; linarith [abs_nonneg (e : ℝ)]
  have rbE : rb * |E| ≤ 1.001 / 2 ^ 10 := by
    rcases g with h | h
    · rw [h, zero_mul]; positivity
    · calc rb * |E| ≤ 1 / 2 ^ 50 * (1.0001 * 2 ^ 40) := mul_le_mul b₁ (E₁.trans (by gcongr)) (abs_nonneg _) (by positivity)
        _ ≤ _ := by norm_num
  have L : |log X| ≤ 300000 := by
    have l := log_two_lt_d9
    have l₀ := log_two_gt_d9
    have h₁ : X ≤ 2 ^ (65 : ℕ) := by norm_num at relB x₄ ⊢; linarith [Xn.2]
    have h₂ : 1 / 2 ^ (65 : ℕ) ≤ X := by norm_num at relB x₃ ⊢; linarith [Xn.1]
    have a₁ := log_le_log X₀ h₁
    have a₂ := log_le_log (by positivity) h₂
    rw [log_pow] at a₁
    rw [one_div, log_inv, log_pow] at a₂
    push_cast at a₁ a₂
    rw [abs_le]; constructor <;> linarith
  have E₂ : |E| ≤ 2 ^ 400 := by
    calc |E| ≤ 1.0001 * 2 ^ 64 := E₁.trans (by gcongr)
      _ ≤ 2 ^ 65 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact pow_kernel b size x₀ d₁ X₀ n₁ n₂ b₀ b₁ r₀ r₁ rbE L E₂ hy

set_option maxHeartbeats 1000000 in
/-- **pow stores the same result in every build**, for every base from 2^-64 to 2^64 and every exponent up to 2^64 in
magnitude that the tiers take (`Mag`, `bits`, `KMax` and `W` are what the code derives from the grids, within their sizes
there). The tiers are as in `trig_determinism`: the double one reads an inexact base for exponents up to 2^40 only and
answers where |y| ≤ 745, the double-double one takes exponents up to 2^62 and answers where |y| ≤ 700. -/
theorem pow_determinism {o : Out} {x e : ℚ} (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64) (he : |(e : ℝ)| ≤ 2 ^ 64)
    {Mag bits bitsE KMax PL W : ℕ} (he' : |(e : ℝ)| ≤ 2 ^ Mag) (hMag : Mag ≤ 2048) (hb : 1 ≤ bits) (hb' : bits ≤ 2048)
    (x₁ : 2 ^ (-(bits : ℤ)) ≤ (x : ℝ)) (x₂ : (x : ℝ) ≤ 2 ^ (bits : ℤ)) (hW : 16 ≤ W) (hW' : W ≤ 1024) (hKM : KMax ≤ 2048)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9)) (hK : o.policy = .wrap → (x : ℝ) ^ (e : ℝ) < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : PowSize) {rdB rdE : Reading}
    (hdbl : dbl = true → o.Small ∧ rdB.Fits x ∧ rdE.Fits e ∧ (rdB = .exact ∨ |(e : ℝ)| ≤ 2 ^ 40))
    {dd : Bool} (es : DdExpSize) (ls : DdLogSize) (top : ∀ full, ls.Abs full ≤ 1 / 2 ^ 74 ∧ ls.Per full ≤ 1 / 2 ^ 100)
    {ddB ddE : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddB.Fits x ∧ ddE.Fits e ∧ |(e : ℝ)| ≤ 2 ^ 62)
    {qu : Bool} {qc : ℝ} (hqu : qu = true → dd = true ∧ IsDouble (x : ℝ) ∧ IsDouble (e : ℝ) ∧ |(e : ℝ)| ≤ 2 ^ 33 ∧ o.factor ≤ 2 ^ 128
      ∧ 1.07 * (1.04e-19 + 1.01e-20 * |(e : ℝ)|) * o.factor ≤ qc)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (powCall x e Mag bits bitsE KMax PL W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ |powY b size x e rdB rdE| ≤ 745
        ∧ (b.fpDecide o (powFpValue b size x e rdB rdE) (powFpBound b size x e rdB rdE)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, |(ddPowY b (b.ddRead x ddB) (b.ddRead e ddE) full).hi| ≤ 700
        ∧ b.ddAnswer o false lo hi margin (ddPowValue b (b.ddRead x ddB) (b.ddRead e ddE) full)
          (ddPowAttemptBound b es ls ddB.rel ddE.rel (b.ddRead x ddB) (b.ddRead e ddE) full) = some s)
      ∨ (qu = true ∧ |b.quickPowY (e : ℝ) (b.quickLogParts (x : ℝ))| ≤ 700
        ∧ b.partsAnswer o false (b.expPartsLimit qc (b.quickPowParts (x : ℝ) e).p) (b.quickPowParts (x : ℝ) e) = some s))
    (b₁ b₂ : Build) :
    (powCall x e Mag bits bitsE KMax PL W quick).result o fast b₁ = (powCall x e Mag bits bitsE KMax PL W quick).result o fast b₂ := by
  have x₀ : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₃
  have hx : 0 < x := by exact_mod_cast x₀
  have y : (x : ℝ) ^ (e : ℝ) = exp (e * log x) := by rw [rpow_def_of_pos x₀, mul_comm]
  have far₀ : (1 : ℝ) / 2 ^ 1000 ≤ x := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) x₃
  have far₁ : (x : ℝ) ≤ 2 ^ 1000 := x₄.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  by_cases hT : |(e : ℝ) * log x| ≤ 65536
  swap
  · -- no tier answers that far out
    refine untiered (fun b s h => ?_) b₁ b₂
    rcases hf b s h with h | ⟨hb, near, -⟩ | ⟨hb, full, near, -⟩ | ⟨hb, near, -⟩
    · exact h
    · obtain ⟨-, f₁, f₂, f₃⟩ := hdbl hb
      exact absurd ((powFp_result b size x₃ x₄ he f₁ f₂ f₃ near).2.trans (by norm_num)) hT
    · obtain ⟨-, f₁, f₂, f₃⟩ := hdd hb
      exact absurd ((ddPow_result b es ls (top full) x₃ x₄ f₃ f₁ f₂ near).2.trans (by norm_num)) hT
    · obtain ⟨-, d₁, d₂, d₃, -⟩ := hqu hb
      exact absurd ((quickPow_range b d₁ far₀ far₁ d₂ d₃ near).trans (by norm_num)) hT
  refine powLike_determinism (c := powCall x e Mag bits bitsE KMax PL W quick) rfl (rpow_pos_of_pos x₀ _) hW hKM hf'
    (fun V hV => ?_) (fun r h => ?_) hK hK' hq (dbl := dbl) (fun h => (hdbl h).1)
    (value := fun b => powFpValue b size x e rdB rdE) (bound := fun b => powFpBound b size x e rdB rdE)
    (pole := fun b => ¬|powY b size x e rdB rdE| ≤ 745) (fun hb b j np _ => ?_) (dd := dd) (fun h => (hdd h).1)
    (ddv := fun b => ddPowValue b (b.ddRead x ddB) (b.ddRead e ddE))
    (ddb := fun b => ddPowAttemptBound b es ls ddB.rel ddE.rel (b.ddRead x ddB) (b.ddRead e ddE))
    (far := fun b full => ¬|(ddPowY b (b.ddRead x ddB) (b.ddRead e ddE) full).hi| ≤ 700) (fun hb b full np => ?_)
    (more := fun b s => qu = true ∧ |b.quickPowY (e : ℝ) (b.quickLogParts (x : ℝ))| ≤ 700
      ∧ b.partsAnswer o false (b.expPartsLimit qc (b.quickPowParts (x : ℝ) e).p) (b.quickPowParts (x : ℝ) e) = some s)
    (fun narrow b s h => ?_) (fun b s h => ?_) b₁ b₂
  · have := mem_precisions_le hW' hV
    have size₁ : bits.size ≤ 12 := Nat.size_le.2 (by omega)
    change PowCase KMax V _ ((x : ℝ) ^ (e : ℝ))
    rw [y]
    exact powCore_spec (mem_precisions hW hV) hb (by omega) hx x₁ x₂ he' hT
  · change (x : ℝ) ^ (e : ℝ) = r
    rw [y]; exact exactPow_spec hx h
  · obtain ⟨-, f₁, f₂, f₃⟩ := hdbl hb
    change KernelResult _ _ ((x : ℝ) ^ (e : ℝ))
    rw [y]; exact (powFp_result b size x₃ x₄ he f₁ f₂ f₃ (not_not.1 np)).1
  · obtain ⟨-, f₁, f₂, f₃⟩ := hdd hb
    change DdResult _ _ ((x : ℝ) ^ (e : ℝ))
    rw [y]; exact (ddPow_result b es ls (top full) x₃ x₄ f₃ f₁ f₂ (not_not.1 np)).1
  · obtain ⟨hb, near, h⟩ := h
    obtain ⟨-, d₁, d₂, d₃, f₁, hc⟩ := hqu hb
    obtain ⟨p₀, n⟩ := quickPow_near b d₁ far₀ far₁ d₂ d₃ near
    rw [← y] at n
    exact parts_answer (c := powCall x e Mag bits bitsE KMax PL W quick) (inRange := false) (by simp) (fun _ => narrow) b n.p n.a n.r n.e
      n.err (partsLimit_le b p₀ (by unfold Out.factor; positivity) f₁ (by positivity) hc) h
  · simpa only [not_not] using hf b s h

/-! ## pow_base -/

/-- The call `pow_base<B>(x)` for an integer base of `bits` bits. -/
noncomputable def powBaseCall (B : ℕ) (x : ℚ) (Mag bits bitsE KMax PL W : ℕ) (quick : ℕ → Quick) : Call where
  y := (B : ℝ) ^ (x : ℝ)
  exact := exactPow PL B x
  steps := steps (powCore Mag KMax bits B x) quick (precisions W bitsE)

/-- The value and the bound of `fp_attempt_pow_base`. -/
noncomputable def powBaseFpValue (b : Build) (size : PowBaseSize) (B : ℕ) (x : ℚ) (rd : Reading) : ℝ :=
  b.powBaseValue size.N (b.lnBase B) (rd.double b x)
noncomputable def powBaseFpBound (b : Build) (size : PowBaseSize) (B : ℕ) (x : ℚ) (rd : Reading) : ℝ :=
  let y := (b.pairExponent 58 (b.lnBase B) (rd.double b x)).1
  let v := powBaseFpValue b size B x rd
  b.powBaseInput rd.rel (b.powBound size.ERel (1 / 2 ^ 100) v y) v y

set_option maxHeartbeats 1000000 in
/-- **pow_base stores the same result in every build**, for every integer base below 2^64 and every exponent up to 1000 in
magnitude; the double-double tier takes exponents up to 700 and answers where |y| ≤ 700. (A larger base, or a larger
exponent, takes the integer path in every build: `untiered`.) -/
theorem powBase_determinism {o : Out} {B : ℕ} (h₂ : 2 ≤ B) (h₆ : B < 2 ^ 64) {x : ℚ} (hx : |(x : ℝ)| ≤ 1000)
    {Mag bits bitsE KMax PL W : ℕ} (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hMag : Mag ≤ 2048) (hb : 1 ≤ bits) (hb' : bits ≤ 2048)
    (hB : (B : ℝ) ≤ 2 ^ (bits : ℤ)) (hW : 16 ≤ W) (hW' : W ≤ 1024) (hKM : KMax ≤ 2048)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9)) (hK : o.policy = .wrap → (B : ℝ) ^ (x : ℝ) < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : PowBaseSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x)
    {dd : Bool} (es : DdExpSize) {ddRd : DdReading} {lo hi margin : ℝ} (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (powBaseCall B x Mag bits bitsE KMax PL W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (powBaseFpValue b size B x rd) (powBaseFpBound b size B x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, |(ddPowBaseY b (b.ddRead x ddRd) (b.lnBase B)).hi| ≤ 700
        ∧ b.ddAnswer o false lo hi margin (ddPowBaseValue b (b.ddRead x ddRd) (b.lnBase B) full)
          (ddPowBaseAttemptBound b es ddRd.rel (b.ddRead x ddRd) (b.lnBase B) full) = some s))
    (b₁ b₂ : Build) :
    (powBaseCall B x Mag bits bitsE KMax PL W quick).result o fast b₁
      = (powBaseCall B x Mag bits bitsE KMax PL W quick).result o fast b₂ := by
  have B₁ : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have B₀ : (0 : ℝ) < B := by linarith
  have y : (B : ℝ) ^ (x : ℝ) = exp (x * log B) := by rw [rpow_def_of_pos B₀, mul_comm]
  have L₀ : 0 ≤ log B := log_nonneg B₁
  have L₁ : log B ≤ 45 := by
    have : log B ≤ log (2 ^ (64 : ℕ)) := log_le_log B₀ (by exact_mod_cast h₆.le)
    rw [log_pow] at this; push_cast at this
    linarith [log_two_lt_d9]
  have hT : |(x : ℝ) * log B| ≤ 65536 := by
    rw [abs_mul, abs_of_nonneg L₀]
    calc _ ≤ (1000 : ℝ) * 45 := by gcongr
      _ ≤ _ := by norm_num
  refine powLike_determinism (c := powBaseCall B x Mag bits bitsE KMax PL W quick) rfl (rpow_pos_of_pos B₀ _) hW hKM hf'
    (fun V hV => ?_) (fun r h => ?_) hK hK' hq (dbl := dbl) (fun h => (hdbl h).1)
    (value := fun b => powBaseFpValue b size B x rd) (bound := fun b => powBaseFpBound b size B x rd)
    (pole := fun _ => False) (fun hb b j _ hj => ?_) (dd := dd) (fun h => (hdd h).1)
    (ddv := fun b => ddPowBaseValue b (b.ddRead x ddRd) (b.lnBase B))
    (ddb := fun b => ddPowBaseAttemptBound b es ddRd.rel (b.ddRead x ddRd) (b.lnBase B))
    (far := fun b _ => ¬|(ddPowBaseY b (b.ddRead x ddRd) (b.lnBase B)).hi| ≤ 700) (fun hb b full np => ?_)
    (more := fun _ _ => False) (fun _ _ _ h => h.elim) (fun b s h => no_more ?_) b₁ b₂
  · have := mem_precisions_le hW' hV
    have size₁ : bits.size ≤ 12 := Nat.size_le.2 (by omega)
    change PowCase KMax V _ ((B : ℝ) ^ (x : ℝ))
    rw [y, ← Rat.cast_natCast (α := ℝ) B]
    exact powCore_spec (mem_precisions hW hV) hb (by omega) (by exact_mod_cast (by omega : 0 < B))
      (by rw [Rat.cast_natCast]; exact (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)).trans B₁)
      (by rw [Rat.cast_natCast]; exact hB) hx' (by rw [Rat.cast_natCast]; exact hT)
  · change (B : ℝ) ^ (x : ℝ) = r
    rw [y, ← Rat.cast_natCast (α := ℝ) B]
    exact exactPow_spec (by exact_mod_cast (by omega : 0 < B)) h
  · -- past 2^1000 nothing decides
    obtain ⟨ho, hrd⟩ := hdbl hb
    obtain ⟨-, n₁, r₀, r₁⟩ := reading_near b hrd
    obtain ⟨o₁, o₂⟩ := lnBase_near b h₂ h₆
    have near : |rd.double b x| ≤ 1001 := by
      have : |rd.double b x| ≤ |(x : ℝ)| + |rd.double b x - x| := by
        calc _ = |(x : ℝ) + (rd.double b x - x)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      have : ((rd.rel : ℚ) : ℝ) * |rd.double b x| ≤ 1 / 2 ^ 50 * |rd.double b x| := by gcongr
      norm_num at this; linarith
    change KernelResult _ _ ((B : ℝ) ^ (x : ℝ))
    rw [y]
    rcases powBase_kernel b size o₁ L₀ L₁ o₂ n₁ r₀ r₁ near with h | ⟨h, d, g₁, g₂⟩
    · exact h
    exfalso
    have s := fpDecide_bound b ho d g₁ g₂ hj
    have f := ho.factor_bounds.1
    rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ 2 ^ (1000 : ℤ)).trans h)] at g₂
    have big : (1 : ℝ) ≤ U * 2 ^ (1000 : ℤ) * 2 ^ (-64 : ℤ) := by
      unfold U
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      exact one_le_zpow₀ (by norm_num) (by norm_num)
    have : U * 2 ^ (1000 : ℤ) * 2 ^ (-64 : ℤ) ≤ 0.8 := by
      refine le_trans ?_ s
      have U₀ := U_pos
      refine mul_le_mul ((mul_le_mul_of_nonneg_left h U₀.le).trans g₂) f (by positivity) (le_trans (by positivity) g₁)
    exact absurd (big.trans this) (by norm_num)
  · obtain ⟨-, hrd⟩ := hdd hb
    obtain ⟨o₁, o₂⟩ := lnBase_near b h₂ h₆
    change DdResult _ _ ((B : ℝ) ^ (x : ℝ))
    rw [y]; exact ddPowBase_result b es full hrd o₁ o₂ (not_not.1 np)
  · rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, full, np, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨hb, id, h⟩)
    · exact .inr (.inr ⟨hb, full, not_not.2 np, h⟩)

end Libq
