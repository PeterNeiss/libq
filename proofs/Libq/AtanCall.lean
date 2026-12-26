module

public import Libq.AtanDDRes
public import Libq.InvHypCall
public import Libq.QuickAtan

/-!
# atan and atan2 store the same result in every build

Calls of `math::atan` and `math::atan2`, with the kernels of both tiers and the integer path: no open hypothesis.
The deep step adds the inputs' bits: a result is at least 2^-(bits + 2) from 0, or 0 exactly, and that precision
resolves it. The integer cores take the fractions as the code holds them, not reduced.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The calls -/

/-- `math::atan` of x, held as n/d. -/
noncomputable def atanCall (x : ℚ) (n d : ℤ) (bits W : ℕ) (quick : ℕ → Quick) : Call where
  y := arctan x
  exact := if x = 0 then some 0 else none
  steps := steps (atanCore n d) quick (precisions W bits)

/-- `math::atan2` of y and x, held as yn/yd and xn/xd: exact for y = 0 and x ≥ 0 alone. -/
noncomputable def atan2Call (y x : ℚ) (yn yd xn xd : ℤ) (bits W : ℕ) (quick : ℕ → Quick) : Call where
  y := atan2R y x
  exact := if y = 0 ∧ 0 ≤ x then some 0 else none
  steps := steps (atan2Core yn yd xn xd) quick (precisions W bits)

/-! ## The values' distance from 0 -/

theorem arctan_ge_min {t : ℝ} (h : 0 ≤ t) : min t 1 / 2 ≤ arctan t := by
  rcases le_total t 1 with h₁ | h₁
  · rw [min_eq_left h₁]
    have s := abs_arctan_sub_atanSum 1 t
    have e : atanSum 1 t = t := by simp [atanSum]
    rw [e, abs_of_nonneg h] at s
    have c : t ^ (2 * 1 + 1) / (2 * 1 + 1 : ℕ) ≤ t / 3 := by
      push_cast
      rw [show t ^ (2 * 1 + 1) = t * (t * t) by ring]
      have : t * t ≤ 1 := by nlinarith
      have : t * (t * t) ≤ t := by nlinarith
      linarith
    push_cast at s c
    linarith [(abs_le.1 s).1]
  · rw [min_eq_right h₁]
    have : arctan 1 ≤ arctan t := arctan_le_arctan_iff.2 h₁
    rw [arctan_one] at this
    linarith [pi_gt_three]

/-- |arctan t| from |t|. -/
theorem abs_arctan_ge {t a : ℝ} (h : a ≤ |t|) : min a 1 / 2 ≤ |arctan t| := by
  have k : min a 1 / 2 ≤ arctan |t| := le_trans (by gcongr) (arctan_ge_min (abs_nonneg t))
  rcases le_total 0 t with h₀ | h₀
  · rw [abs_of_nonneg h₀] at k; rw [abs_of_nonneg (arctan_nonneg.2 h₀)]; exact k
  · rw [abs_of_nonpos h₀] at k
    have : arctan t ≤ 0 := by have := arctan_le_arctan_iff.2 h₀; rwa [arctan_zero] at this
    rw [abs_of_nonpos this, ← arctan_neg]; exact k

theorem arctan_gap {x : ℚ} (h : x ≠ 0) {bits : ℕ} (hd : x.den ≤ 2 ^ bits) : 1 / 2 ^ (bits + 2) ≤ |arctan x| := by
  refine gap_mono ?_
  rw [← pow_gap]
  exact abs_arctan_ge (rat_far h hd)

theorem atan2_gap {y x : ℚ} (hne : ¬(y = 0 ∧ 0 ≤ x)) {by' bx : ℕ} (hd : y.den ≤ 2 ^ by') (hm : |(x : ℝ)| ≤ 2 ^ bx) :
    1 / 2 ^ (by' + bx + 2) ≤ |atan2R y x| := by
  have big : (1 : ℝ) / 2 ^ (by' + bx + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have π₀ := pi_gt_three
  unfold atan2R
  rcases lt_trichotomy (x : ℝ) 0 with hx | hx | hx
  · rw [ite_eq_right (by linarith), ite_eq_left hx]
    have a := abs_lt.1 (show |arctan ((y : ℝ) / x)| < π / 2 by
      rw [abs_lt]; exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩)
    split_ifs
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have hy : y ≠ 0 := fun h => hne ⟨h, by exact_mod_cast hx.ge⟩
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    split_ifs with h₁ h₂
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_neg, abs_of_pos (by linarith)]; linarith
    · exact absurd (le_antisymm (not_lt.1 h₁) (not_lt.1 h₂)) hy'
  · rw [ite_eq_left hx]
    have hy : y ≠ 0 := fun h => hne ⟨h, by exact_mod_cast hx.le⟩
    have f := rat_far hy hd
    have q : 1 / 2 ^ (by' + bx) ≤ |(y : ℝ) / x| := by
      rw [abs_div, abs_of_pos hx, le_div_iff₀ hx, pow_add]
      calc 1 / (2 ^ by' * 2 ^ bx) * (x : ℝ) ≤ 1 / (2 ^ by' * 2 ^ bx) * 2 ^ bx := by
            gcongr; rwa [abs_of_pos hx] at hm
        _ = 1 / 2 ^ by' := by field_simp
        _ ≤ _ := f
    refine gap_mono ?_
    rw [← pow_gap]
    exact abs_arctan_ge q

/-! ## The two functions -/

/-- **atan stores the same result in every build**, for x held as n/d with `x.den ≤ 2^bits` (`input_bits`). The double
tier reads any x; the double-double tier one that is 0 or from 2^-256 to 2^380 in magnitude, a double with the quick kernel
where `qk` holds, or with its parts where `pk` does, and there up to 2^45. `inside` says that this tier skips the range check,
`inRange` that the double one does. -/
theorem atan_determinism {o : Out} {inRange : Bool} (hr : inRange = true → o.first ≤ o.index (-2) ∧ o.index 2 ≤ o.last)
    {x : ℚ} {n d : ℤ} (hx : (x : ℝ) = n / d) (d₀ : 0 < d)
    {bits W : ℕ} (hb : bits ≤ 2048) (hd : x.den ≤ 2 ^ bits) (hW : 16 ≤ W) (hW' : W ≤ 1024) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AtanSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x)
    {dd : Bool} (ddSize : DdAtanSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) ∧ |(x : ℝ)| ≤ 2 ^ 380)
    {qk : Bool} {qMargin qBound : ℝ} (hqk : qk = true → dd = true ∧ QuickConsts o lo hi qMargin ∧ IsDouble (x : ℝ) ∧ |(x : ℝ)| ≤ 2 ^ 45
      ∧ 3e-22 ≤ qBound)
    {pk : Bool} {limit : ℝ} (hpk : pk = true → dd = true ∧ IsDouble (x : ℝ) ∧ |(x : ℝ)| ≤ 2 ^ 45
      ∧ limit ≤ 1 / 2 - 1.0002 * (3.1e-22 * o.factor) - 1.01 / 2 ^ 41)
    {inside : Bool} (hin : inside = true → o.Holds (arctan (x : ℝ)))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n', (atanCall x n d bits W quick).tableEntry o n' = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (atanFpValue b size x rd) (atanFpBound b size x rd)).bind (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o inside lo hi margin (ddAtanValue b x ddRd full) (ddAtanBound b ddSize x ddRd full) = some s)
      ∨ (qk = true ∧ b.ddAnswer o inside lo hi qMargin (b.quickPair o (b.quickAtan (x : ℝ))) qBound = some s)
      ∨ (pk = true ∧ b.partsAnswer o inside limit (b.quickAtanParts (x : ℝ)) = some s))
    (b₁ b₂ : Build) : (atanCall x n d bits W quick).result o fast b₁ = (atanCall x n d bits W quick).result o fast b₂ := by
  have holds : inRange = true → o.Holds (atanCall x n d bits W quick).y := fun hi => by
    have a := abs_lt.1 (show |arctan (x : ℝ)| < 2 by
      have : |arctan (x : ℝ)| < π / 2 := by
        rw [abs_lt]; exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
      linarith [pi_lt_d2])
    exact ⟨(hr hi).1.trans (o.index_mono a.1.le), (o.index_mono a.2.le).trans (hr hi).2⟩
  refine ahyp_frame (c := atanCall x n d bits W quick) (inRange := inRange) rfl hW hb hf'
    (fun V hV => by
      have := atanCore_spec (mem_precisions hW hV) ((mem_precisions_le hW' hV).trans (by norm_num)) (n := n) d₀
      change CoreSpec _ (arctan (x : ℝ)) V
      rwa [hx])
    (fun hz => arctan_gap (fun h => by simp [atanCall, h] at hz) hd)
    (fun r h => by unfold atanCall at h ⊢; split_ifs at h with h₀; cases h; simp [h₀])
    (fun r h => by unfold atanCall at h ⊢; split_ifs at h with h₀; simp [h₀]) hq (fun h => (hdbl h).1)
    (pole := fun _ => False) (fun h b j _ _ => atan_result b size (hdbl h).2) (dd := false) (lo := lo) (hi := hi)
    (margin := margin) (by simp) (ddv := fun b => ddAtanValue b x ddRd) (ddb := fun b => ddAtanBound b ddSize x ddRd)
    (far := fun _ _ => False) (by simp)
    (more := fun b s => (dd = true ∧ ∃ full, b.ddAnswer o inside lo hi margin (ddAtanValue b x ddRd full)
        (ddAtanBound b ddSize x ddRd full) = some s)
      ∨ (qk = true ∧ b.ddAnswer o inside lo hi qMargin (b.quickPair o (b.quickAtan (x : ℝ))) qBound = some s)
      ∨ (pk = true ∧ b.partsAnswer o inside limit (b.quickAtanParts (x : ℝ)) = some s))
    (fun narrow b s h => ?_) (fun b s h => ?_) (fun hi => holds hi) b₁ b₂
  · rcases h with ⟨h₀, full, hs⟩ | ⟨hb, hs⟩ | ⟨hb, hs⟩
    · -- the lean and the full kernel
      exact dd_answer (c := atanCall x n d bits W quick) hin (hdd h₀).1
        (ddAtan_result b ddSize (hdd h₀).2.2.1 (hdd h₀).2.2.2 (hdd h₀).2.1 full) (fun _ => narrow) hs
    · -- the quick one as a pair
      obtain ⟨h₀, hc, h₁, h₂, h₃⟩ := hqk hb
      obtain ⟨k₁, k₂, k₃, k₄⟩ := quickAtan_err b h₁ h₂
      refine quick_answer (c := atanCall x n d bits W quick) hin (fun _ => narrow) b hc (hdd h₀).1.lo_le (hdd h₀).1.hi_ge k₁ k₂
        ?_ ?_ hs
      · have : 5 * U * |(b.quickAtan (x : ℝ)).lo| ≤ 5 * U * 1.6e-7 := by have := U_pos; gcongr
        rw [U_val] at *; linarith
      · change |(b.quickAtan (x : ℝ)).val - arctan x| ≤ _; linarith
    · -- and in parts
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hpk hb
      obtain ⟨k₁, k₂, k₃, k₄, -, k₅⟩ := quickAtanParts_err b h₁ h₂
      exact parts_answer (c := atanCall x n d bits W quick) hin (fun _ => narrow) b k₁ k₂ k₃ (k₄.trans (by norm_num)) k₅ h₃ hs
  rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, full, h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨hb, id, h⟩)
  · exact .inr (.inr (.inr (.inl ⟨hb, full, h⟩)))
  · exact .inr (.inr (.inr (.inr h)))

/-- **atan2 stores the same result in every build**, for y and x held as yn/yd and xn/xd, with `y.den ≤ 2^by` and
`|x| ≤ 2^bx` where by + bx are the bits of the deep step (`input_bits` of both: a magnitude's bits and a denominator's).
The double tier reads an x that is 0 or past 2^-64, the double-double tier inputs that are 0 or from 2^-256 to 2^380;
both skip the range check where the output holds [−4, 4] (`inRange`). -/
theorem atan2_determinism {o : Out} {inRange : Bool} (hr : inRange = true → o.first ≤ o.index (-4) ∧ o.index 4 ≤ o.last)
    {y x : ℚ} {yn yd xn xd : ℤ} (hy : (y : ℝ) = yn / yd) (hx : (x : ℝ) = xn / xd) (yd₀ : 0 < yd) (xd₀ : 0 < xd)
    {by' bx bits W : ℕ} (hbits : by' + bx = bits) (hb : bits ≤ 2048) (hd : y.den ≤ 2 ^ by') (hm : |(x : ℝ)| ≤ 2 ^ bx)
    (hW : 16 ≤ W) (hW' : W ≤ 1024) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AtanSize) {ry rx : Reading}
    (hdbl : dbl = true → o.Small ∧ ry.Fits y ∧ rx.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 64 ≤ |(x : ℝ)|))
    {dd : Bool} (ddSize : DdAtanSize) {dy dx : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ dy.Fits y ∧ dx.Fits x ∧ (y = 0 ∨ 1 / 2 ^ 256 ≤ |(y : ℝ)|)
      ∧ |(y : ℝ)| ≤ 2 ^ 380 ∧ (x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) ∧ |(x : ℝ)| ≤ 2 ^ 380)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n', (atan2Call y x yn yd xn xd bits W quick).tableEntry o n' = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (atan2FpValue b size y x ry rx) (atan2FpBound b size y x ry rx)).bind (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o inRange lo hi margin (ddAtan2Value b y x dy dx full) (ddAtan2Bound b ddSize dy dx full) = some s))
    (b₁ b₂ : Build) :
    (atan2Call y x yn yd xn xd bits W quick).result o fast b₁ = (atan2Call y x yn yd xn xd bits W quick).result o fast b₂ := by
  refine ahyp_frame (c := atan2Call y x yn yd xn xd bits W quick) (inRange := inRange) rfl hW hb hf'
    (fun V hV => by
      have := atan2Core_spec (mem_precisions hW hV) ((mem_precisions_le hW' hV).trans (by norm_num)) (yn := yn) (xn := xn)
        yd₀ xd₀
      change CoreSpec _ (atan2R (y : ℝ) x) V
      rwa [hy, hx])
    (fun hz => by
      rw [← hbits]
      exact atan2_gap (fun h => by simp [atan2Call, h] at hz) hd hm)
    (fun r h => by
      unfold atan2Call at h ⊢; split_ifs at h with h₀; cases h
      obtain ⟨h₁, h₂⟩ := h₀
      have : (0 : ℝ) ≤ x := by exact_mod_cast h₂
      rcases this.lt_or_eq with h₃ | h₃
      · simp [atan2R, h₁, h₃]
      · simp [atan2R, h₁, ← h₃])
    (fun r h => by
      unfold atan2Call at h ⊢; split_ifs at h with h₀; cases h
      obtain ⟨h₁, h₂⟩ := h₀
      have : (0 : ℝ) ≤ x := by exact_mod_cast h₂
      rcases this.lt_or_eq with h₃ | h₃
      · simp [atan2R, h₁, h₃]
      · simp [atan2R, h₁, ← h₃]) hq (fun h => (hdbl h).1)
    (pole := fun _ => False) (fun h b j _ _ => atan2_result b size (hdbl h).2.1 (hdbl h).2.2.1 (hdbl h).2.2.2)
    (fun h => (hdd h).1) (far := fun _ _ => False)
    (fun h b full _ => by
      obtain ⟨-, f₁, f₂, f₃, f₄, f₅, f₆⟩ := hdd h
      exact ddAtan2_result b ddSize f₃ f₄ f₅ f₆ f₁ f₂ full) (more := fun _ _ => False) (fun _ _ _ h => h.elim)
    (fun b s h => no_more ?_) (fun hi => ?_) b₁ b₂
  · rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, full, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨hb, id, h⟩)
    · exact .inr (.inr ⟨hb, full, id, h⟩)
  · have a : |atan2R (y : ℝ) x| ≤ 4 := by
      have π₁ := pi_lt_d2
      have b₁ : |arctan ((y : ℝ) / x)| < π / 2 := by
        rw [abs_lt]; exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
      have := abs_lt.1 b₁
      have π₀ := pi_gt_three
      unfold atan2R
      split_ifs with h₁ h₂ h₃ h₄ h₅
      · rw [abs_le]; constructor <;> linarith
      · have : arctan ((y : ℝ) / x) ≤ 0 := by
          have := arctan_le_arctan_iff.2 (div_nonpos_of_nonneg_of_nonpos h₃ h₂.le); rwa [arctan_zero] at this
        rw [abs_le]; constructor <;> linarith
      · have : 0 ≤ arctan ((y : ℝ) / x) := arctan_nonneg.2 (div_nonneg_of_nonpos (not_le.1 h₃).le h₂.le)
        rw [abs_le]; constructor <;> linarith
      all_goals rw [abs_le]; constructor <;> linarith
    have a' := abs_le.1 a
    exact ⟨(hr hi).1.trans (o.index_mono a'.1), (o.index_mono a'.2).trans (hr hi).2⟩

end Libq
