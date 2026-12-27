module

public import Libq.DDDecide

/-!
# A function of one input on every tier

The answers may come from a compile-time table, from the double tier,
or from the double-double tier's lean or full kernel, whichever of them take the output. Two builds store the same
result where the kernels keep their bounds and the integer path decides whatever a tier does.
-/

@[expose] public section

namespace Libq

/-- Determinism from one fact on each answer: it comes from the table, or from a decided attempt that is proved, where the
integer path decides too. -/
theorem determinism_of {c : Call} {o : Out} {fast : Build → Option Stored} (exact_eq : ∀ r, c.exact = some r → c.y = r)
    (cores : ∀ s ∈ c.steps, ∀ j, o.settle s = some j → o.store j = o.correct c.y)
    (from_ : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s) ∨ ∃ a : Attempt, a.Proved o c.y
      ∧ (c.exact = none → o.Resolves c.steps c.y) ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s)
    (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  classical
  -- the attempt that answers, where one does
  let good (b : Build) (a : Attempt) : Prop := a.Proved o c.y ∧ (c.exact = none → o.Resolves c.steps c.y)
    ∧ ∃ s j, fast b = some s ∧ a.index b o = some j ∧ o.finish a.inRange j = some s
  let attempts (b : Build) : List Attempt := if h : ∃ a, good b a then [h.choose] else []
  have mem : ∀ {b a}, a ∈ attempts b → good b a := fun {b a} h => by
    change a ∈ (if h : ∃ a, good b a then [h.choose] else []) at h
    split_ifs at h with h'
    · rw [List.mem_singleton.1 h]; exact h'.choose_spec
    · cases h
  refine determinism (attempts := attempts) ⟨fun b s h => ?_, exact_eq, cores, fun b a h => (mem h).1, fun b a h _ => (mem h).2.1⟩ b₁ b₂
  rcases from_ b s h with h' | ⟨a, h₁, h₂, j, h₃, h₄⟩
  · exact .inl h'
  · right
    have ex : ∃ a, good b a := ⟨a, h₁, h₂, s, j, h, h₃, h₄⟩
    obtain ⟨-, -, s', j', h₅, h₆, h₇⟩ := ex.choose_spec
    rw [h, Option.some.injEq] at h₅
    refine ⟨ex.choose, ?_, j', h₆, by rw [h₅]; exact h₇⟩
    change _ ∈ (if h : ∃ a, good b a then [h.choose] else [])
    rw [dite_eq_left ex]; exact List.mem_singleton.2 rfl

/-- What a double-double kernel's proof gives: its value and bound for the true value `y`. -/
structure DdResult (v : DD ℝ) (bound y : ℝ) : Prop where
  ok : v.Fair
  bound_ge : 0 ≤ bound
  close : |v.val - y| ≤ 1.2 * bound

/-- What the integer path has to show after the double tier: some precision decides, or the guess is right. -/
def Call.Decides (c : Call) (o : Out) : Prop :=
  (∃ s ∈ c.steps, s.refuse = false ∧ (o.decide s.approx).isSome) ∨ o.store (o.guess c.steps) = o.correct c.y

/-- And after the double-double tier: some precision decides outright, or leaves an interval far below what the tier's
margin does. -/
def Call.Narrow (c : Call) (o : Out) : Prop := ∃ s ∈ c.steps, s.refuse = false ∧ ((o.decide s.approx).isSome
  ∨ (s.approx.Holds c.y ∧ s.approx.error ≠ 2 ^ 64 - 1 ∧ 2 * s.approx.error * 2 ^ (-s.approx.scale) * o.factor ≤ U / 2))

theorem settles {o : Out} {s : Step} (hf : s.refuse = false) (hd : (o.decide s.approx).isSome) : (o.settle s).isSome :=
  orElse_isSome _ (by simpa [hf] using hd)

/-- No further attempt. -/
theorem no_more {A B C : Prop} (h : A ∨ B ∨ C) : A ∨ B ∨ C ∨ False := h.imp id (.imp id .inl)

/-- An answer past an end, as `determinism_of` takes it. -/
theorem past_answer {c : Call} {o : Out} (narrow : c.exact = none → c.Narrow o) {s : Stored}
    (h : o.policy = .clamp ∧ ((s = .slot o.first ∧ o.index c.y < o.first - 2) ∨ (s = .slot o.last ∧ o.last + 2 < o.index c.y)))
    (b : Build) : ∃ a : Attempt, a.Proved o c.y ∧ (c.exact = none → o.Resolves c.steps c.y)
      ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s := by
  obtain ⟨hp, h⟩ := h
  have ends : (s = .slot o.first ∧ round o.mode (o.index c.y) < o.first) ∨ (s = .slot o.last ∧ o.last < round o.mode (o.index c.y)) :=
    h.imp (fun h => ⟨h.1, round_below (by linarith [h.2])⟩) (fun h => ⟨h.1, round_above (by linarith [h.2])⟩)
  refine ⟨.past (round o.mode (o.index c.y)), ⟨by simp [Attempt.inRange], rfl⟩, fun hz => ?_, _, rfl, ?_⟩
  · obtain ⟨s', hs, hf, hd⟩ := narrow hz
    refine .inl ⟨s', hs, settles hf ?_⟩
    rcases hd with h' | ⟨h₃, h₄, h₅⟩
    · exact h'
    · exact decide_past hp (h.imp (·.2) (·.2)) h₃ h₄ h₅
  · have := o.hr
    unfold Out.finish
    rcases ends with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · rw [ite_eq_right (by simp [Attempt.inRange]; omega), ite_eq_left hp, ite_eq_left h']
    · rw [ite_eq_right (by simp [Attempt.inRange]; omega), ite_eq_left hp, ite_eq_right (by omega)]

/-- An answer of the double-double tier. -/
theorem dd_answer {c : Call} {o : Out} {inRange : Bool} (hr : inRange = true → o.Holds c.y) {b : Build} {lo hi margin : ℝ}
    (hd : DdConsts o lo hi margin) {v : DD ℝ} {bound : ℝ} (k : DdResult v bound c.y) (narrow : c.exact = none → c.Narrow o)
    {s : Stored} (h : b.ddAnswer o inRange lo hi margin v bound = some s) :
    ∃ a : Attempt, a.Proved o c.y ∧ (c.exact = none → o.Resolves c.steps c.y)
      ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s := by
  obtain ⟨k₁, k₂, k₃⟩ := k
  unfold Machine.ddAnswer at h
  dsimp only at h
  split at h
  · obtain ⟨δ, e₁, -, e₃, e₄, -⟩ := ddValueIndex_near b hd.p_lt hd.q_lt k₁ (m := 1.01 * 2 ^ 100) (by norm_num)
    refine past_answer narrow (ddPast_sound b hd.p_lt hd.q_lt hd.lo_le hd.hi_ge (fun h₂ => e₁.trans ?_) k₂ k₃ h) b
    set t := b.ddValueIndex o v
    have r := b.rnd_err t.val
    have r' := abs_sub_abs_le_abs_sub t.val (b.rnd t.val)
    have r'' := abs_sub_abs_le_abs_sub t.hi (-t.lo)
    rw [abs_sub_comm] at r'
    rw [sub_neg_eq_add, abs_neg] at r''
    change |t.hi| - |t.lo| ≤ |t.val| at r''
    have hη := η_le_200; have hη₀ := η_pos
    have hU := U_val
    have big : |t.hi| ≤ 1.001 * (1.01 * 2 ^ 100) + 1 / 2 := by
      rw [U_val] at r e₃; norm_num at hη h₂ ⊢; linarith
    have d := e₄ big
    refine d.trans ?_
    rw [hU]; split_ifs <;> norm_num
  · obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    have input := ddTry_input b hd k₁ k₂ k₃ hr h₁ (y' := c.y) (by rw [sub_self, abs_zero]; have := U_pos; positivity)
    refine ⟨.dd inRange lo hi margin (b.rnd (3 / 2 * (b.ddFactor o).hi)) bound (b.ddValueIndex o v).hi (b.ddValueIndex o v).lo,
      ⟨hr, _, _, input⟩, fun hz => ?_, j, h₁, h₂⟩
    obtain ⟨s, hs, hf, hd'⟩ := narrow hz
    refine .inl ⟨s, hs, settles hf ?_⟩
    rcases hd' with h | ⟨h₃, h₄, h₅⟩
    · exact h
    · exact decide_of_dd b hd k₁ k₂ k₃ hr h₁ h₃ h₄ h₅

/-- The answer of an attempt whose value is left as it is (`quickPair`). -/
theorem quick_answer {c : Call} {o : Out} {inRange : Bool} (hr : inRange = true → o.Holds c.y) (narrow : c.exact = none → c.Narrow o)
    (b : Build) {lo hi margin : ℝ} (h : QuickConsts o lo hi margin) (hlo : lo + 256 ≤ o.first) (hhi : o.last + 256 ≤ hi)
    {v : DD ℝ} {bound : ℝ} (d₁ : IsDouble v.hi) (d₂ : IsDouble v.lo) (hl : 5 * U * |v.lo| ≤ bound)
    (hy : |v.val - c.y| ≤ 1.2 * bound) {s : Stored}
    (hs : b.ddAnswer o inRange lo hi margin (b.quickPair o v) bound = some s) :
    ∃ a : Attempt, a.Proved o c.y ∧ (c.exact = none → o.Resolves c.steps c.y)
      ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s := by
  have b₀ : 0 ≤ bound := le_trans (by have := U_pos; positivity) hl
  by_cases hdy : o.Dyadic
  swap
  · -- normalized first
    have e : b.quickPair o v = b.twoSum v.hi v.lo := ite_eq_right hdy
    obtain ⟨s₁, s₂, -⟩ := b.twoSum_spec d₁ d₂
    rw [e] at hs
    exact dd_answer hr (h.other hdy) ⟨s₁, b₀, by rw [s₂]; exact hy⟩ narrow hs
  unfold Machine.ddAnswer at hs
  dsimp only at hs
  split at hs
  · have e : b.quickPair o v = v := ite_eq_left hdy
    rw [e] at hs
    refine past_answer narrow (ddPast_sound b h.p_lt h.q_lt hlo hhi (fun _ => ?_) b₀ hy hs) b
    exact (quickIndex_near b h.p_lt h.q_lt hdy d₁ d₂).2.trans (by have := η_le_200; have := η_pos; norm_num at *; linarith)
  · obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hs
    have input := fun {y'} near => quickTry_input b h d₁ d₂ hl hy hr h₁ (y' := y') near
    refine ⟨.dd inRange lo hi margin (b.rnd (3 / 2 * (b.ddFactor o).hi)) bound (b.ddValueIndex o (b.quickPair o v)).hi
      (b.ddValueIndex o (b.quickPair o v)).lo, ⟨hr, input (by rw [sub_self, abs_zero]; have := U_pos; positivity)⟩, fun hz => ?_,
      j, h₁, h₂⟩
    obtain ⟨s, hs, hf, hd⟩ := narrow hz
    refine .inl ⟨s, hs, settles hf ?_⟩
    rcases hd with h | ⟨h₃, h₄, h₅⟩
    · exact h
    · refine decide_of_near (j := j) (fun y' near => ?_) h₃ h₄ h₅
      obtain ⟨ε, W, i⟩ := input near
      exact b.ddDecide_sound i h₁

/-- `dd_decide_parts` on a dyadic notch, and what follows its index. -/
def Machine.partsAnswer {α : Type} [Field α] [LinearOrder α] [FloorRing α] (b : Machine α) (o : Out) (inRange : Bool) (limit : α)
    (v : QuickParts α) : Option Stored :=
  if o.Dyadic then (b.partsDecide o inRange (o.q / o.p) limit v).bind (o.finish inRange) else none

theorem partsDecide_pos {b : Build} {o : Out} {inRange : Bool} {f limit : ℝ} {v : QuickParts ℝ} {j : ℤ}
    (h : b.partsDecide o inRange f limit v = some j) : 0 < limit := by
  unfold Machine.partsDecide at h
  dsimp only at h
  split_ifs at h <;> exact lt_of_le_of_lt (abs_nonneg _) (by assumption)

/-- The answer of an attempt on a kernel's parts: `E` is the kernel's error with the roundings at the size of its rest. -/
theorem parts_answer {c : Call} {o : Out} {inRange : Bool} (hr : inRange = true → o.Holds c.y) (narrow : c.exact = none → c.Narrow o)
    (b : Build) {limit E : ℝ} {v : QuickParts ℝ} (dp : IsDouble v.p) (da : IsDouble v.a) (dr : IsDouble v.r) (he : |v.e| ≤ 2 ^ 100)
    (hy : |v.p + (v.a * v.e + v.r) - c.y| + U * (|v.r| + |v.a * v.e + v.r|) ≤ E)
    (hl : limit ≤ 1 / 2 - 1.0002 * (E * o.factor) - 1.01 / 2 ^ 41) {s : Stored} (hs : b.partsAnswer o inRange limit v = some s) :
    ∃ a : Attempt, a.Proved o c.y ∧ (c.exact = none → o.Resolves c.steps c.y)
      ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  unfold Machine.partsAnswer at hs
  split_ifs at hs with hd
  change (b.partsDecide o inRange o.factor limit v).bind _ = _ at hs
  obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hs
  have l₀ := partsDecide_pos h₁
  have hU := U_val
  have E₀ : 0 ≤ E * o.factor := mul_nonneg (le_trans (by have := U_pos; positivity) hy) f₀.le
  -- for a true value next to it too: the integer path's interval
  have input : ∀ {y' : ℝ}, |o.index y' - o.index c.y| ≤ U / 2 → Build.PartsInput o o.factor limit v (E * o.factor + U / 2) y' :=
    fun {y'} near => by
    refine ⟨?_, dp, da, dr, ?_, he, by rw [hU]; linarith, by rw [hU]; linarith⟩
    · obtain ⟨hp, hq⟩ := hd
      refine ⟨(o.q.log2 : ℤ) - o.p.log2, ?_⟩
      rw [Out.factor, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
      congr 1 <;> exact_mod_cast (by assumption)
    · have e₁ : (v.p + (v.a * v.e + v.r)) * o.factor - o.index y'
          = (v.p + (v.a * v.e + v.r) - c.y) * o.factor - (o.index y' - o.index c.y) := by rw [o.index_eq c.y]; ring
      have m := mul_le_mul_of_nonneg_right hy f₀.le
      rw [e₁, abs_mul v.r, abs_mul (v.a * v.e + v.r), abs_of_pos f₀]
      have := abs_sub ((v.p + (v.a * v.e + v.r) - c.y) * o.factor) (o.index y' - o.index c.y)
      rw [abs_mul, abs_of_pos f₀] at this
      linarith
  refine ⟨.parts inRange o.factor limit v, ⟨hr, _, input (by rw [sub_self, abs_zero]; have := U_pos; positivity)⟩, fun hz => ?_,
    j, h₁, h₂⟩
  obtain ⟨s, hs, hf, hd⟩ := narrow hz
  refine .inl ⟨s, hs, settles hf ?_⟩
  rcases hd with h | ⟨h₃, h₄, h₅⟩
  · exact h
  · exact decide_of_near (j := j) (fun y' near => b.partsDecide_sound (input near) h₁) h₃ h₄ h₅

/-- **Determinism on every tier.** `dbl` and `dd` say which of the tiers take the output, and `full` which of the two
kernels answered. The code leaves the calls where `pole` or `far` holds to the next path, so the kernels' facts are
asked elsewhere alone, and the double one's for a result that decides. The tiers may skip the range check (`inRange`)
where the output holds every value. `more` are the answers of a further attempt with its own proof. -/
theorem every_tier_and {c : Call} {o : Out} {inRange : Bool} (hr : inRange = true → o.Holds c.y)
    (exact_eq : ∀ r, c.exact = some r → c.y = r)
    (cores : ∀ s ∈ c.steps, ∀ j, o.settle s = some j → o.store j = o.correct c.y)
    {dbl : Bool} (ho : dbl = true → o.Small) {value bound : Build → ℝ} {pole : Build → Prop}
    (double : dbl = true → ∀ (b : Build) (j : ℤ), ¬pole b → b.fpDecide o (value b) (bound b) = some j →
      KernelResult (value b) (bound b) c.y ∧ (c.exact = none → c.Decides o))
    {dd : Bool} {lo hi margin : ℝ} (hd : dd = true → DdConsts o lo hi margin) {ddv : Build → Bool → DD ℝ}
    {ddb : Build → Bool → ℝ} {far : Build → Bool → Prop}
    (ddk : dd = true → ∀ b full, ¬far b full → DdResult (ddv b full) (ddb b full) c.y ∧ (c.exact = none → c.Narrow o))
    {more : Build → Stored → Prop} (hm : ∀ b s, more b s → ∃ a : Attempt, a.Proved o c.y
      ∧ (c.exact = none → o.Resolves c.steps c.y) ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬pole b ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, ¬far b full ∧ b.ddAnswer o inRange lo hi margin (ddv b full) (ddb b full) = some s)
      ∨ more b s)
    (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  refine determinism_of exact_eq cores (fun b s h => ?_) b₁ b₂
  rcases hf b s h with h | ⟨hb, hp, h⟩ | ⟨hb, full, hp, h⟩ | h
  · exact .inl h
  · obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨k₁, k₂, k₃, k₄⟩, deep⟩ := double hb b j hp h₁
    have : (0 : ℝ) < bound b := lt_of_lt_of_le (by positivity) k₂
    refine .inr ⟨.double inRange (value b) (bound b), ⟨hr, ho hb, k₁, k₂, k₃, by linarith⟩, fun hz => ?_, j, h₁, h₂⟩
    rcases deep hz with ⟨s, hs, hf, hd⟩ | hg
    · exact .inl ⟨s, hs, settles hf hd⟩
    · exact .inr hg
  · obtain ⟨k, narrow⟩ := ddk hb b full hp
    exact .inr (dd_answer hr (hd hb) k narrow h)
  · exact .inr (hm b s h)

/-- The same without a further attempt. -/
theorem every_tier {c : Call} {o : Out} {inRange : Bool} (hr : inRange = true → o.Holds c.y)
    (exact_eq : ∀ r, c.exact = some r → c.y = r)
    (cores : ∀ s ∈ c.steps, ∀ j, o.settle s = some j → o.store j = o.correct c.y)
    {dbl : Bool} (ho : dbl = true → o.Small) {value bound : Build → ℝ} {pole : Build → Prop}
    (double : dbl = true → ∀ (b : Build) (j : ℤ), ¬pole b → b.fpDecide o (value b) (bound b) = some j →
      KernelResult (value b) (bound b) c.y ∧ (c.exact = none → c.Decides o))
    {dd : Bool} {lo hi margin : ℝ} (hd : dd = true → DdConsts o lo hi margin) {ddv : Build → Bool → DD ℝ}
    {ddb : Build → Bool → ℝ} {far : Build → Bool → Prop}
    (ddk : dd = true → ∀ b full, ¬far b full → DdResult (ddv b full) (ddb b full) c.y ∧ (c.exact = none → c.Narrow o))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬pole b ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, ¬far b full ∧ b.ddAnswer o inRange lo hi margin (ddv b full) (ddb b full) = some s))
    (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ :=
  every_tier_and hr exact_eq cores ho double hd ddk (more := fun _ _ => False) (fun _ _ h => h.elim)
    (fun b s h => (hf b s h).imp id (.imp id .inl)) b₁ b₂

/-- **Determinism of a function whose kernels hold everywhere.** `deep` and `narrow` say that some precision of the integer
path decides where a tier does, and `more` as in `every_tier_and`. -/
theorem one_input {c : Call} {o : Out} {inRange : Bool} (hr : inRange = true → o.Holds c.y)
    {dbl : Bool} (ho : dbl = true → o.Small) {value bound : Build → ℝ}
    (kernel : dbl = true → ∀ b, KernelResult (value b) (bound b) c.y)
    {dd : Bool} {lo hi margin : ℝ} (hd : dd = true → DdConsts o lo hi margin) {ddv : Build → Bool → DD ℝ}
    {ddb : Build → Bool → ℝ} (ddk : dd = true → ∀ b full, DdResult (ddv b full) (ddb b full) c.y)
    (exact_eq : ∀ r, c.exact = some r → c.y = r)
    (cores : ∀ s ∈ c.steps, ∀ j, o.settle s = some j → o.store j = o.correct c.y)
    (deep : dbl = true → c.exact = none → ∀ (b : Build) (j : ℤ), b.fpDecide o (value b) (bound b) = some j → ∃ s ∈ c.steps,
      s.refuse = false ∧ (o.decide s.approx).isSome)
    (narrow : dd = true → c.exact = none → c.Narrow o)
    {more : Build → Stored → Prop} (hm : ∀ b s, more b s → ∃ a : Attempt, a.Proved o c.y
      ∧ (c.exact = none → o.Resolves c.steps c.y) ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o inRange lo hi margin (ddv b full) (ddb b full) = some s)
      ∨ more b s)
    (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  refine every_tier_and hr exact_eq cores ho (value := value) (bound := bound) (pole := fun _ => False)
    (fun hb b j _ hj => ⟨kernel hb b, fun hz => .inl (deep hb hz b j hj)⟩) hd (ddv := ddv) (ddb := ddb) (far := fun _ _ => False)
    (fun hb b full _ => ⟨ddk hb b full, narrow hb⟩) hm (fun b s h => ?_) b₁ b₂
  rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, full, h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨hb, id, h⟩)
  · exact .inr (.inr (.inl ⟨hb, full, id, h⟩))
  · exact .inr (.inr (.inr h))

/-! ## Roundings of the bounds -/

theorem rnd_ge (b : Build) {x : ℝ} (hx : 0 ≤ x) : x * (1 - U) - η ≤ b.rnd x := by
  have := (abs_le.1 (b.rnd_err x)).1
  rw [abs_of_nonneg hx] at this; linarith

theorem prod_ge (b : Build) (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y * (1 - U) - η ≤ b.prod n x y := by
  have := (abs_le.1 (b.prod_err n x y)).1
  rw [abs_of_nonneg (by positivity)] at this; linarith

theorem tiny_η : 1000 * η ≤ 1 / 2 ^ 500 := by
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  rw [e]
  exact Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- What `dd_attempt` adds to a kernel's bound: the input's rounding times the slope. Nothing for an exact input. -/
def Machine.ddInputBound {α : Type} [Field α] [LinearOrder α] (b : Machine α) (rd : DdReading) (bound x slope : α) : α :=
  if rd.rel = 0 then bound else b.rnd (bound + b.prod 33 (b.rnd ((rd.rel : α) * |x|)) slope)

theorem DdReading.rel_cases (rd : DdReading) : rd.rel = 0 ∨ ((rd.rel : ℚ) : ℝ) = 1 / 2 ^ 100 := by
  cases rd
  · exact .inl rfl
  · exact .inr (by norm_num [DdReading.rel])
  · exact .inr (by norm_num [DdReading.rel])

/-- The added part, from below. -/
theorem ddInputBound_ge (b : Build) (rd : DdReading) {bound x slope : ℝ} (hs : 0 ≤ slope)
    (h₀ : 500 * η * (1 + slope) ≤ bound) :
    0.99 * (bound + ((rd.rel : ℚ) : ℝ) * |x| * slope) ≤ b.ddInputBound rd bound x slope := by
  have hU := U_val
  have hη := η_pos
  have ηs : 0 ≤ η * slope := by positivity
  have b₀ : 500 * η ≤ bound := by linarith
  unfold Machine.ddInputBound
  rcases rd.rel_cases with h | h
  · rw [ite_eq_left h, h]; simp; linarith
  · rw [ite_eq_right (by intro e; rw [e] at h; norm_num at h)]
    set r := ((rd.rel : ℚ) : ℝ) * |x| with hr
    have r₀ : 0 ≤ r := by rw [hr, h]; positivity
    have a₁ := rnd_ge b r₀
    have a₂ := b.rnd_nonneg r₀
    have a₃ := prod_ge b 33 a₂ hs
    have a₄ : (r * (1 - U) - η) * slope ≤ b.rnd r * slope := by gcongr
    have rs : 0 ≤ r * slope := by positivity
    have p₀ : 0.999 * (r * slope) - 2 * (η * slope) - 2 * η ≤ b.prod 33 (b.rnd r) slope := by
      have : 0 ≤ b.rnd r * slope := by positivity
      rw [hU] at *; linarith
    have s₀ : 0 ≤ bound + b.prod 33 (b.rnd r) slope := by linarith
    have a₅ := rnd_ge b s₀
    rw [hU] at a₅; linarith

/-! ## The shared shape of a function

A new function needs its kernels' errors, how its value moves with the input, and its core at one last precision. -/

/-- What `fp_attempt` adds to the double kernel's bound, as `ddInputBound`. -/
def Machine.fpInputBound {α : Type} [Field α] [LinearOrder α] (b : Machine α) (rd : Reading) (bound x slope : α) : α :=
  match rd with
  | .exact => bound
  | .index _ _ _ => b.rnd (bound + b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) slope)

/-- The double tier's result from the kernel's at the double `x'` that it reads. -/
theorem fp_result (b : Build) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) {f : ℝ → ℝ} {v B slope : ℝ} (hv : IsDouble v)
    (hB : IsDouble B) (h₀ : 2 ^ (-500 : ℤ) ≤ B) (hU : U * |v| ≤ B) (hs : 0 ≤ slope) (hη : η * slope ≤ 0.001 * B)
    (close : |v - f (rd.double b x)| ≤ 1.187 * B)
    (move : |rd.double b x - x| ≤ 1 / 2 ^ 50 * |rd.double b x| →
      |f (rd.double b x) - f x| ≤ 1.1 * (1 / 2 ^ 50 * |rd.double b x| * slope) + 0.005 * B) :
    KernelResult v (b.fpInputBound rd B (rd.double b x) slope) (f x) := by
  have B₀ : 0 < B := lt_of_lt_of_le (by positivity) h₀
  cases rd with
  | exact => exact ⟨hv, h₀, hU, by change |v - f x| ≤ 1.187 * B at close; change |v - f x| ≤ 1.2 * B; linarith⟩
  | index p q j =>
    obtain ⟨p₀, q₀, -, q₁, e⟩ := hrd
    have near := inputDouble_err b p₀ q₀ q₁ j
    have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
    rw [← e'] at near
    have m := move near
    change |v - f (b.inputDouble p q j)| ≤ _ at close
    change |f (b.inputDouble p q j) - f x| ≤ 1.1 * (1 / 2 ^ 50 * |b.inputDouble p q j| * slope) + _ at m
    change KernelResult v (b.rnd (B + b.prod 12 (b.rnd (1 / 2 ^ 50 * |b.inputDouble p q j|)) slope)) (f x)
    set X := 1 / 2 ^ 50 * |b.inputDouble p q j|
    have X₀ : 0 ≤ X := by positivity
    have r₀ := b.rnd_nonneg X₀
    have a₁ := rnd_ge b X₀
    have a₂ := prod_ge b 12 r₀ hs
    have a₃ : (X * (1 - U) - η) * slope ≤ b.rnd X * slope := by gcongr
    have Q₀ : 0 ≤ b.prod 12 (b.rnd X) slope := by
      unfold Machine.prod; split_ifs
      · positivity
      · exact b.rnd_nonneg (by positivity)
    have Xs : 0 ≤ X * slope := by positivity
    have small : 1000 * η ≤ B := (Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))).trans h₀
    have ge : B ≤ b.rnd (B + b.prod 12 (b.rnd X) slope) := by
      calc B = b.rnd B := (b.rnd_eq hB).symm
        _ ≤ _ := b.rnd_mono (by linarith)
    have a₄ := rnd_ge b (by linarith : 0 ≤ B + b.prod 12 (b.rnd X) slope)
    refine ⟨hv, h₀.trans ge, hU.trans ge, ?_⟩
    have tri : |v - f x| ≤ |v - f (b.inputDouble p q j)| + |f (b.inputDouble p q j) - f x| := by
      calc _ = |(v - f (b.inputDouble p q j)) + (f (b.inputDouble p q j) - f x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
    rw [U_val] at *; linarith

/-- The input's part of the bound, for an input that is no double exactly. -/
theorem fpInputBound_input (b : Build) {rd : Reading} (h : rd ≠ .exact) {B x slope : ℝ} (s₀ : 0 ≤ slope)
    (hη : 3 * η * (1 + slope) ≤ 0.001 * B) : 0.99 * (1 / 2 ^ 50 * |x| * slope) ≤ b.fpInputBound rd B x slope := by
  cases rd with
  | exact => exact absurd rfl h
  | index p q j =>
    change _ ≤ b.rnd (B + b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) slope)
    have hU := U_val
    have hη₀ := η_pos
    have ηs : 0 ≤ η * slope := by positivity
    set Y := 1 / 2 ^ 50 * |x|
    have Y₀ : 0 ≤ Y := by positivity
    have r₀ : 0 ≤ b.rnd Y := b.rnd_nonneg Y₀
    have a₁ := rnd_ge b Y₀
    have a₂ := prod_ge b 12 r₀ s₀
    have a₃ : (Y * (1 - U) - η) * slope ≤ b.rnd Y * slope := by gcongr
    have Ys : 0 ≤ Y * slope := by positivity
    have Q₀ : 0 ≤ b.prod 12 (b.rnd Y) slope := by
      unfold Machine.prod; split_ifs
      · positivity
      · exact b.rnd_nonneg (by positivity)
    have a₄ := rnd_ge b (by linarith : 0 ≤ B + b.prod 12 (b.rnd Y) slope)
    rw [hU] at a₂ a₃ a₄; linarith

theorem fpInputBound_ge (b : Build) (rd : Reading) {B x slope : ℝ} (hB : IsDouble B) (s₀ : 0 ≤ slope) :
    B ≤ b.fpInputBound rd B x slope := by
  cases rd with
  | exact => exact le_rfl
  | index p q j =>
    change B ≤ b.rnd (B + b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) slope)
    have r₀ : 0 ≤ b.rnd (1 / 2 ^ 50 * |x|) := b.rnd_nonneg (by positivity)
    have Q₀ : 0 ≤ b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) slope := by
      unfold Machine.prod; split_ifs
      · positivity
      · exact b.rnd_nonneg (by positivity)
    calc B = b.rnd B := (b.rnd_eq hB).symm
      _ ≤ _ := b.rnd_mono (by linarith)

/-- The double-double tier's result from a kernel's at the double-double that it reads. -/
theorem dd_result (b : Build) {x : ℚ} {rd : DdReading} (hrd : rd.Fits x) {f : ℝ → ℝ} {v : DD ℝ} {A B slope : ℝ} (hv : v.Ok)
    (A₀ : 0 ≤ A) (close : |v.val - f (b.ddRead x rd).val| ≤ A) (hB : 0.98 * A ≤ B) (hs : 0 ≤ slope)
    (hη : 500 * η * (1 + slope) ≤ B)
    (move : |(b.ddRead (x : ℝ) rd).val - x| ≤ ((rd.rel : ℚ) : ℝ) * |(b.ddRead (x : ℝ) rd).hi| →
      |f (b.ddRead x rd).val - f x| ≤ 1.05 * (((rd.rel : ℚ) : ℝ) * |(b.ddRead (x : ℝ) rd).hi| * slope) + 0.05 * A) :
    DdResult v (b.ddInputBound rd B (b.ddRead (x : ℝ) rd).hi slope) (f x) := by
  obtain ⟨-, r₂, -⟩ := ddRead_near b hrd
  have m := move r₂
  have g := ddInputBound_ge b rd (x := (b.ddRead (x : ℝ) rd).hi) hs hη
  have ρ₀ := (abs_nonneg _).trans r₂
  have ρs := mul_nonneg ρ₀ hs
  refine ⟨hv, by linarith, ?_⟩
  calc |v.val - f x| = |(v.val - f (b.ddRead x rd).val) + (f (b.ddRead x rd).val - f x)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Which fast tiers take a call, how each reads the input, and what the code fixes for the output. -/
structure TierUse (o : Out) (x : ℚ) (W : ℕ) where
  dbl : Bool
  rd : Reading
  hdbl : dbl = true → o.Small ∧ rd.Fits x
  dd : Bool
  ddRd : DdReading
  lo : ℝ
  hi : ℝ
  margin : ℝ
  hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x ∧ o.factor ≤ 2 ^ ((W : ℤ) - 9)

/-- Every answer of the tiers before the integer path comes from the compile-time table, or from a decided kernel result
of a tier in use. -/
def TierUse.Answers {o : Out} {x : ℚ} {W : ℕ} (t : TierUse o x W) (c : Call) (inRange : Bool) (value bound : Build → ℝ)
    (ddv : Build → Bool → DD ℝ) (ddb : Build → Bool → ℝ) (fast : Build → Option Stored) : Prop :=
  ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
    ∨ (t.dbl = true ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish inRange) = some s)
    ∨ (t.dd = true ∧ ∃ full, b.ddAnswer o inRange t.lo t.hi t.margin (ddv b full) (ddb b full) = some s)

/-- The core's result at precision `V` decides outright, or is an interval whose width is far below what the tiers leave. -/
def TierUse.Resolves {o : Out} {x : ℚ} {W : ℕ} (t : TierUse o x W) (y : ℝ) (bound : Build → ℝ) (a : Approx) : Prop :=
  (o.decide a).isSome ∨ (a.Holds y ∧ a.error ≠ 2 ^ 64 - 1
    ∧ (t.dbl = true → ∀ b, 2 * (a.error : ℝ) * 2 ^ (-a.scale) ≤ 0.05 * bound b)
    ∧ (t.dd = true → 2 * (a.error : ℝ) * 2 ^ (-a.scale) * o.factor ≤ U / 2))

/-- **Determinism** from the kernels and one precision of the integer path that resolves what they decide. -/
theorem one_input_at {c : Call} {o : Out} {x : ℚ} {W : ℕ} (t : TierUse o x W) {inRange : Bool}
    (hr : inRange = true → o.Holds c.y) {value bound : Build → ℝ} {ddv : Build → Bool → DD ℝ} {ddb : Build → Bool → ℝ}
    (kernel : t.dbl = true → ∀ b, KernelResult (value b) (bound b) c.y)
    (ddk : t.dd = true → ∀ b full, DdResult (ddv b full) (ddb b full) c.y)
    (exact_eq : ∀ r, c.exact = some r → c.y = r)
    (cores : ∀ s ∈ c.steps, ∀ j, o.settle s = some j → o.store j = o.correct c.y)
    (last : c.exact = none → ∃ s ∈ c.steps, s.refuse = false ∧ t.Resolves c.y bound s.approx)
    {fast : Build → Option Stored} (hf : t.Answers c inRange value bound ddv ddb fast) (b₁ b₂ : Build) :
    c.result o fast b₁ = c.result o fast b₂ := by
  refine one_input hr (fun h => (t.hdbl h).1) kernel (fun h => (t.hdd h).1) ddk exact_eq cores
    (fun hb hz b j hj => ?_) (fun hb hz => ?_) (more := fun _ _ => False) (fun _ _ h => h.elim) (fun b s h => no_more (hf b s h)) b₁ b₂
  · obtain ⟨s, hs, h₀, h⟩ := last hz
    refine ⟨s, hs, h₀, ?_⟩
    rcases h with h | ⟨h₁, h₂, h₃, -⟩
    · exact h
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := kernel hb b
      exact decide_of_fp b (t.hdbl hb).1 k₁ k₂ k₃ k₄ hj h₁ h₂ (h₃ hb b)
  · obtain ⟨s, hs, h₀, h⟩ := last hz
    refine ⟨s, hs, h₀, ?_⟩
    rcases h with h | ⟨h₁, h₂, -, h₃⟩
    · exact .inl h
    · exact .inr ⟨h₁, h₂, h₃ hb⟩

/-- What a quick kernel's parts are to the true value `y`: doubles whose rest is at most `L`, off by at most `E` with the
roundings at the size of the rest. -/
structure QuickParts.Near (v : QuickParts ℝ) (y E L : ℝ) : Prop where
  p : IsDouble v.p
  a : IsDouble v.a
  r : IsDouble v.r
  e : |v.e| ≤ 2 ^ 100
  rest : |v.a * v.e + v.r| ≤ L
  err : |v.p + (v.a * v.e + v.r) - y| + U * (|v.r| + |v.a * v.e + v.r|) ≤ E

/-- The parts' sum as a pair. -/
def Machine.pairOf {α : Type} [Field α] (b : Machine α) (v : QuickParts α) : DD α := ⟨v.p, b.rnd (v.a * v.e + v.r)⟩

theorem QuickParts.Near.pair {v : QuickParts ℝ} {y E L : ℝ} (h : v.Near y E L) (b : Build) : |(b.pairOf v).val - y| ≤ E + η := by
  have r := b.rnd_err (v.a * v.e + v.r)
  have e := h.err
  have t := abs_add_le (v.p + (v.a * v.e + v.r) - y) (b.rnd (v.a * v.e + v.r) - (v.a * v.e + v.r))
  rw [show v.p + (v.a * v.e + v.r) - y + (b.rnd (v.a * v.e + v.r) - (v.a * v.e + v.r))
    = v.p + b.rnd (v.a * v.e + v.r) - y by ring] at t
  have n : 0 ≤ U * |v.r| := by have := U_pos; positivity
  change |v.p + b.rnd (v.a * v.e + v.r) - y| ≤ _
  linarith

/-- An answer of a quick kernel, as a pair or in parts. -/
theorem quick_kernel_answer {c : Call} {o : Out} {inside : Bool} (hin : inside = true → o.Holds c.y)
    (narrow : c.exact = none → c.Narrow o) (b : Build) {lo hi qMargin qBound limit E L : ℝ} (h : QuickConsts o lo hi qMargin)
    (hlo : lo + 256 ≤ o.first) (hhi : o.last + 256 ≤ hi) {v : QuickParts ℝ} (near : v.Near c.y E L)
    (h₁ : 5.01 * U * L + 10 * η ≤ qBound) (h₂ : |(b.pairOf v).val - c.y| ≤ 1.2 * qBound)
    (h₃ : o.Dyadic → limit ≤ 1 / 2 - 1.0002 * (E * o.factor) - 1.01 / 2 ^ 41) {s : Stored}
    (hs : b.ddAnswer o inside lo hi qMargin (b.quickPair o (b.pairOf v)) qBound = some s ∨ b.partsAnswer o inside limit v = some s) :
    ∃ a : Attempt, a.Proved o c.y ∧ (c.exact = none → o.Resolves c.steps c.y)
      ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s := by
  have hU := U_val
  have hη := η_pos
  rcases hs with hs | hs
  · have r := b.rnd_err (v.a * v.e + v.r)
    have k := near.rest
    refine quick_answer hin narrow b h hlo hhi near.p (b.rnd_double _) ?_ h₂ hs
    change 5 * U * |b.rnd (v.a * v.e + v.r)| ≤ _
    have := abs_sub_abs_le_abs_sub (b.rnd (v.a * v.e + v.r)) (v.a * v.e + v.r)
    have m : |b.rnd (v.a * v.e + v.r)| ≤ (1 + U) * L + η := by
      have : U * |v.a * v.e + v.r| ≤ U * L := by have := U_pos; gcongr
      linarith
    have L₀ : 0 ≤ L := (abs_nonneg _).trans k
    calc _ ≤ 5 * U * ((1 + U) * L + η) := by have := U_pos; gcongr
      _ ≤ _ := by rw [hU] at h₁ ⊢; norm_num at h₁ ⊢; linarith
  · have hd : o.Dyadic := by
      unfold Machine.partsAnswer at hs
      split_ifs at hs with hd
      exact hd
    exact parts_answer hin narrow b near.p near.a near.r near.e near.err (h₃ hd) hs

/-- **Determinism of a function with a quick kernel**, for one precision of the integer path that resolves what the kernels
decide. `qu` says that the quick kernel goes first, with the parts `v` and what the code takes for their bound; `inside` that
it and the double-double kernels skip the range check. -/
theorem one_input_quick {c : Call} {o : Out} {x : ℚ} {W : ℕ} (t : TierUse o x W) {value bound : Build → ℝ}
    {ddv : Build → Bool → DD ℝ} {ddb : Build → Bool → ℝ} (kernel : t.dbl = true → ∀ b, KernelResult (value b) (bound b) c.y)
    (ddk : t.dd = true → ∀ b full, DdResult (ddv b full) (ddb b full) c.y)
    (exact_eq : ∀ r, c.exact = some r → c.y = r)
    (cores : ∀ s ∈ c.steps, ∀ j, o.settle s = some j → o.store j = o.correct c.y)
    (last : c.exact = none → ∃ s ∈ c.steps, s.refuse = false ∧ t.Resolves c.y bound s.approx)
    {inside : Bool} (hin : inside = true → o.Holds c.y) {qu : Bool} {v : Build → QuickParts ℝ} {qMargin : ℝ}
    {qBound limit : Build → ℝ} (hq : qu = true → t.dd = true ∧ QuickConsts o t.lo t.hi qMargin ∧ ∀ b, ∃ E L,
      (v b).Near c.y E L ∧ 5.01 * U * L + 10 * η ≤ qBound b ∧ |(b.pairOf (v b)).val - c.y| ≤ 1.2 * qBound b
        ∧ (o.Dyadic → limit b ≤ 1 / 2 - 1.0002 * (E * o.factor) - 1.01 / 2 ^ 41))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
      ∨ (t.dbl = true ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish false) = some s)
      ∨ (t.dd = true ∧ ∃ full, b.ddAnswer o inside t.lo t.hi t.margin (ddv b full) (ddb b full) = some s)
      ∨ (qu = true ∧ (b.ddAnswer o inside t.lo t.hi qMargin (b.quickPair o (b.pairOf (v b))) (qBound b) = some s
        ∨ b.partsAnswer o inside (limit b) (v b) = some s)))
    (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  have narrow : t.dd = true → c.exact = none → c.Narrow o := fun hb hz => by
    obtain ⟨s, hs, h₀, h⟩ := last hz
    refine ⟨s, hs, h₀, ?_⟩
    rcases h with h | ⟨h₁, h₂, -, h₃⟩
    · exact .inl h
    · exact .inr ⟨h₁, h₂, h₃ hb⟩
  refine one_input (inRange := false) (by simp) (fun h => (t.hdbl h).1) kernel (dd := false) (lo := t.lo) (hi := t.hi)
    (margin := t.margin) (by simp) (ddv := ddv) (ddb := ddb) (by simp) exact_eq cores (fun hb hz b j hj => ?_) (by simp)
    (more := fun b s => (t.dd = true ∧ ∃ full, b.ddAnswer o inside t.lo t.hi t.margin (ddv b full) (ddb b full) = some s)
      ∨ (qu = true ∧ (b.ddAnswer o inside t.lo t.hi qMargin (b.quickPair o (b.pairOf (v b))) (qBound b) = some s
        ∨ b.partsAnswer o inside (limit b) (v b) = some s))) (fun b s h => ?_) (fun b s h => ?_) b₁ b₂
  · obtain ⟨s, hs, h₀, h⟩ := last hz
    refine ⟨s, hs, h₀, ?_⟩
    rcases h with h | ⟨h₁, h₂, h₃, -⟩
    · exact h
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := kernel hb b
      exact decide_of_fp b (t.hdbl hb).1 k₁ k₂ k₃ k₄ hj h₁ h₂ (h₃ hb b)
  · rcases h with ⟨hb, full, h⟩ | ⟨hb, h⟩
    · exact dd_answer hin (t.hdd hb).1 (ddk hb b full) (narrow hb) h
    · obtain ⟨h₀, hc, near⟩ := hq hb
      obtain ⟨E, L, n, h₁, h₂, h₃⟩ := near b
      exact quick_kernel_answer hin (narrow h₀) b hc (t.hdd h₀).1.lo_le (t.hdd h₀).1.hi_ge n h₁ h₂ h₃ h
  · exact (hf b s h).imp id (.imp id .inr)

/-- Near 0, within 9/20 of a notch, an interval that keeps the value's sign decides. -/
theorem decide_near_zero {o : Out} {y : ℝ} {a : Approx} (hh : a.Holds y) (ne : a.error ≠ 2 ^ 64 - 1)
    (g₂ : 2 * (a.error : ℝ) * 2 ^ (-a.scale) * o.factor ≤ 0.001) (gap : 2 * (a.error : ℝ) * 2 ^ (-a.scale) < |y|)
    (small : |y| * o.factor ≤ 9 / 20) : (o.decide a).isSome := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  have hs : (0 : ℝ) < 2 ^ (-a.scale) := by positivity
  set g := 2 * (a.error : ℝ) * 2 ^ (-a.scale) with hg
  obtain ⟨l₁, l₂⟩ := hh.le
  have both : ∀ n : ℤ, |(n : ℝ) * 2 ^ (-a.scale) - y| ≤ g → o.exactIndex n a.scale = round o.mode (o.index y) := fun n h => by
    rw [o.exactIndex_eq, o.index_eq, o.index_eq]
    set y' := (n : ℝ) * 2 ^ (-a.scale)
    have d : |y' * o.factor - y * o.factor| ≤ 0.001 := by
      rw [← sub_mul, abs_mul, abs_of_pos f₀]
      exact (mul_le_mul_of_nonneg_right h f₀.le).trans g₂
    have s : |y * o.factor| ≤ 9 / 20 := by rw [abs_mul, abs_of_pos f₀]; exact small
    have b₁ := abs_le.1 s; have b₂ := abs_le.1 d
    by_cases hm : o.mode.isNearest = true
    · rw [round_near hm (j := 0) (by rw [abs_lt]; push_cast; constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]),
        round_near hm (j := 0) (by rw [abs_lt]; push_cast; constructor <;> linarith [b₁.1, b₁.2])]
    · have hm' : o.mode.isNearest = false := by simpa using hm
      have h' := abs_le.1 h
      have g₀ : 0 ≤ g := (abs_nonneg _).trans h
      rcases le_total 0 y with hp | hp
      · rw [abs_of_nonneg hp] at gap
        have p₁ : 0 < y' := by linarith [h'.1]
        have p₂ : 0 < y := by linarith
        rw [round_inside hm' (j := 0) (by push_cast; positivity) (by push_cast; linarith [b₁.2, b₂.2]),
          round_inside hm' (j := 0) (by push_cast; positivity) (by push_cast; linarith [b₁.2])]
      · rw [abs_of_nonpos hp] at gap
        have p₁ : y' * o.factor < 0 := mul_neg_of_neg_of_pos (by linarith [h'.2]) f₀
        have p₂ : y * o.factor < 0 := mul_neg_of_neg_of_pos (by linarith) f₀
        rw [round_inside hm' (j := -1) (by push_cast; linarith [b₁.1, b₂.1]) (by push_cast; linarith),
          round_inside hm' (j := -1) (by push_cast; linarith [b₁.1]) (by push_cast; linarith)]
  have lo := both (a.value - a.error) (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
  have hi := both (a.value + a.error) (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
  unfold Out.decide
  rw [lo, hi]
  split_ifs <;> simp_all

/-- For functions with a relative error that also reach 0: an interval of at most 2^-59.6 of a notch resolves them, if it
keeps the value's sign where the double tier is in use. -/
theorem resolves_far {o : Out} {x : ℚ} {W : ℕ} (t : TierUse o x W) {y : ℝ} {value bound : Build → ℝ}
    (kernel : t.dbl = true → ∀ b, KernelResult (value b) (bound b) y) {a : Approx} (hh : a.Holds y)
    (ne : a.error ≠ 2 ^ 64 - 1) (g₂ : 2 * (a.error : ℝ) * 2 ^ (-a.scale) * o.factor ≤ 40 / 2 ^ 65)
    (gap : t.dbl = true → 2 * (a.error : ℝ) * 2 ^ (-a.scale) < |y|) : t.Resolves y bound a := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  have half : 2 * (a.error : ℝ) * 2 ^ (-a.scale) * o.factor ≤ U / 2 := g₂.trans (by rw [U_val]; norm_num)
  have hs : (0 : ℝ) < 2 ^ (-a.scale) := by positivity
  set g := 2 * (a.error : ℝ) * 2 ^ (-a.scale) with hg
  cases hb : t.dbl with
  | false => exact .inr ⟨hh, ne, by simp [hb], fun _ => half⟩
  | true =>
  rcases le_total (1 / 4) (|y| * o.factor) with big | small
  · -- away from 0 the kernel's bound is far wider than the error
    refine .inr ⟨hh, ne, fun _ b => ?_, fun _ => half⟩
    obtain ⟨-, k₂, k₃, k₄⟩ := kernel hb b
    have : |y| ≤ |value b| + |value b - y| := by
      calc |y| = |value b - (value b - y)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have : U * |y| ≤ 1.01 * bound b := by
      have : U * |y| ≤ U * (|value b| + 1.2 * bound b) := by have := U_pos; gcongr; linarith
      have : 0 < bound b := lt_of_lt_of_le (by positivity) k₂
      rw [U_val] at *; linarith
    refine le_of_mul_le_mul_right ?_ f₀
    have : U * (1 / 4) ≤ 1.01 * bound b * o.factor := by
      calc U * (1 / 4) ≤ U * (|y| * o.factor) := by have := U_pos; gcongr
        _ = U * |y| * o.factor := by ring
        _ ≤ _ := by gcongr
    change g * o.factor ≤ _
    rw [U_val] at this
    norm_num at g₂ this; linarith
  · -- near 0 both ends of the interval keep the value's sign, and stay within a notch of 0
    exact .inl (decide_near_zero hh ne (g₂.trans (by norm_num)) (gap hb) (small.trans (by norm_num)))

end Libq
