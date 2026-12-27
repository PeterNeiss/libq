module

public import Libq.Sqrt

/-!
# sqrt and hypot store the same result in every build

Calls of `math::sqrt` and `math::hypot`, with the kernels of both tiers and the integer path: no open hypothesis.
-/

@[expose] public section

namespace Libq
open Real

/-! ## sqrt -/

/-- The call `sqrt(x)`, whose grid has `near` bits. -/
noncomputable def sqrtCall (x : ℚ) (near W : ℕ) (quick : ℕ → Quick) : Call where
  y := √x
  exact := sqrtExact x
  steps := steps (sqrtCore x) quick (precisions W (3 * near / 2 - 24))

/-- The bounds of the two tiers' attempts, whose values are the roots of what they read. -/
noncomputable def sqrtFpBound (b : Build) (rel : ℝ) (x : ℚ) (rd : Reading) : ℝ :=
  b.sqrtBound rel rd.rel (rd.double b x) (b.root (rd.double b x))
noncomputable def ddSqrtBound (b : Build) (rel : ℝ) (x : ℚ) (rd : DdReading) : ℝ :=
  let X := b.ddRead (x : ℝ) rd
  let v := b.ddSqrt X
  b.ddInputBound rd (b.ddRootBound rel v.hi) X.hi |if X.hi = 0 then 0 else b.rnd (v.hi / X.hi)|

theorem sqrtExact_zero : sqrtExact 0 = some 0 := by
  have z : iroot 2 0 = 0 := by unfold iroot; rfl
  unfold sqrtExact; simp [z]

/-- A value of 0 with a bound of 0 decides 0, or nothing. -/
theorem fpDecide_zero (b : Build) {o : Out} {j : ℤ} (h : b.fpDecide o 0 0 = some j) : j = 0 := by
  have z := b.rnd_eq isDouble_zero
  have n : b.nint 0 = 0 := by
    have h := b.nint_near 0
    rw [zero_sub, abs_neg] at h
    have : |((b.nint 0 : ℤ) : ℝ)| < 1 := by linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  unfold Machine.fpDecide at h
  simp only [zero_mul, abs_zero, z, n, Machine.prod, ite_self, add_zero, Int.floor_zero, Int.cast_zero, sub_self] at h
  split_ifs at h <;> simp_all

/-- A reading of 0 is 0. -/
theorem reading_zero (b : Build) {rd : Reading} (h : rd.Fits 0) : rd.double b 0 = 0 := by
  obtain ⟨-, n, -, r₁⟩ := reading_rel b h
  rw [Rat.cast_zero, sub_zero] at n
  have : ((rd.rel : ℚ) : ℝ) * |rd.double b 0| ≤ 1 / 2 ^ 50 * |rd.double b 0| := by gcongr
  exact abs_nonpos_iff.1 (by norm_num at this; linarith [abs_nonneg (rd.double b 0)])

/-- Where the value and its bound are 0, the double tier's answer is the exact 0 of the table. -/
theorem zero_answer {c : Call} {o : Out} (ex : c.exact = some 0) {b : Build} {s : Stored}
    (h : (b.fpDecide o 0 0).bind (o.finish false) = some s) : ∃ n, c.tableEntry o n = some s := by
  obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  have r : round o.mode (o.index ((0 : ℚ) : ℝ)) = 0 := by
    rw [Rat.cast_zero, o.index_eq, zero_mul]; exact_mod_cast round_int o.mode 0
  rw [fpDecide_zero b h₁, ← r] at h₂
  exact ⟨0, by simp only [Call.tableEntry, ex]; exact congrArg some (o.finish_sound (by simp) h₂).symm⟩

theorem sqrtCore_unit {x : ℚ} (hx : 0 ≤ x) {y : ℝ} (e : y = √x) (V : ℕ) :
    (sqrtCore x V).Holds y ∧ (sqrtCore x V).error = 1 ∧ (sqrtCore x V).scale = (V + 2 : ℕ) := by
  rw [e]; exact ⟨sqrtCore_holds hx V, rfl, rfl⟩

/-- **sqrt stores the same result in every build**, for `x` 0 or from 2^-256 to 2^400, and on the double tier from 2^-64
to 2^64. The tiers are as in `trig_determinism`; the double-double one has one kernel. -/
theorem sqrt_determinism {o : Out} {x : ℚ} (hx : 0 ≤ x) (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ (x : ℝ)) (x₁ : (x : ℝ) ≤ 2 ^ 400)
    {near W : ℕ} (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} {rel : ℝ} (hr : 1.0000000001 * U ≤ rel) {rd : Reading}
    (hdbl : dbl = true → o.Small ∧ rd.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 64 ≤ (x : ℝ)) ∧ (x : ℝ) ≤ 2 ^ 64)
    {dd : Bool} {ddRel : ℝ} (hd : 7 / 2 ^ 106 ≤ ddRel) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (sqrtCall x near W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (b.root (rd.double b x)) (sqrtFpBound b rel x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ b.ddAnswer o false lo hi margin (b.ddSqrt (b.ddRead x ddRd)) (ddSqrtBound b ddRel x ddRd) = some s))
    (b₁ b₂ : Build) : (sqrtCall x near W quick).result o fast b₁ = (sqrtCall x near W quick).result o fast b₂ := by
  have exact_eq : ∀ r, (sqrtCall x near W quick).exact = some r → (sqrtCall x near W quick).y = r :=
    fun r h => sqrtExact_spec hx h
  rcases eq_or_ne x 0 with rfl | xn
  · -- at 0 the double tier's answer is the exact one
    have ex : (sqrtCall 0 near W quick).exact = some 0 := sqrtExact_zero
    refine rootLike_determinism (c := sqrtCall 0 near W quick) rfl hW hf' (sqrtCore_unit le_rfl rfl) exact_eq hq (dbl := false)
      (by simp) (by simp) (value := fun _ => 0) (bound := fun _ => 0) (by simp) (dd := dd) (fun h => (hdd h).1)
      (ddv := fun b _ => b.ddSqrt (b.ddRead ((0 : ℚ) : ℝ) ddRd)) (ddb := fun b _ => ddSqrtBound b ddRel 0 ddRd)
      (fun h b _ => ddSqrt_result b hd x₀ x₁ (hdd h).2) (fun b s h => ?_) b₁ b₂
    rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, h⟩
    · exact .inl h
    · left
      obtain ⟨ho, hrd, -, -⟩ := hdbl hb
      have X₀ := reading_zero b hrd
      have v₀ : b.root 0 = 0 := by rw [b.root_eq, sqrt_zero, b.rnd_eq isDouble_zero]
      have B₀ : sqrtFpBound b rel 0 rd = 0 := by
        unfold sqrtFpBound Machine.sqrtBound; rw [X₀, v₀]
        simp [Machine.prod, b.rnd_eq isDouble_zero]
      rw [X₀, v₀, B₀] at h
      exact zero_answer ex h
    · exact .inr (.inr ⟨hb, true, h⟩)
  have y₀ : 0 < √(x : ℝ) := sqrt_pos.2 (by exact_mod_cast lt_of_le_of_ne hx xn.symm)
  refine rootLike_determinism (c := sqrtCall x near W quick) rfl hW hf' (sqrtCore_unit hx rfl) exact_eq hq (dbl := dbl)
    (fun h => (hdbl h).1) (fun h _ => ?_) (value := fun b => b.root (rd.double b x)) (bound := fun b => sqrtFpBound b rel x rd)
    (fun h b => ?_) (dd := dd) (fun h => (hdd h).1) (ddv := fun b _ => b.ddSqrt (b.ddRead x ddRd))
    (ddb := fun b _ => ddSqrtBound b ddRel x ddRd) (fun h b _ => ddSqrt_result b hd x₀ x₁ (hdd h).2) (fun b s h => ?_) b₁ b₂
  · change 1 / 2 ^ 64 ≤ |√(x : ℝ)|
    rw [abs_of_pos y₀]
    have := (hdbl h).2.2.1.resolve_left xn
    refine le_sqrt_of_sq_le (le_trans ?_ this); norm_num
  · obtain ⟨-, hrd, a, c⟩ := hdbl h
    obtain ⟨-, n, r₀, r₁⟩ := reading_rel b hrd
    exact sqrt_kernel b hr (a.resolve_left xn) c n r₀ r₁
  · rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨hb, h⟩)
    · exact .inr (.inr ⟨hb, true, h⟩)

/-! ## hypot -/

/-- The call `hypot(x, y)`: the root of the exact x² + y², whose grid has `near` bits (`hypot_near`). -/
noncomputable def hypotCall (x y : ℚ) (near W : ℕ) (quick : ℕ → Quick) : Call where
  y := √((x : ℝ) ^ 2 + (y : ℝ) ^ 2)
  exact := sqrtExact (x ^ 2 + y ^ 2)
  steps := steps (sqrtCore (x ^ 2 + y ^ 2)) quick (precisions W (3 * near / 2 - 24))

noncomputable def hypotFpValue (b : Build) (x y : ℚ) (rx ry : Reading) : ℝ := b.hypot (rx.double b x) (ry.double b y)
noncomputable def hypotFpBound (b : Build) (rel : ℝ) (x y : ℚ) (rx ry : Reading) : ℝ :=
  b.hypotBound rel rx.rel ry.rel (rx.double b x) (ry.double b y) (hypotFpValue b x y rx ry)
noncomputable def ddHypotValue (b : Build) (x y : ℚ) (rx ry : DdReading) : DD ℝ := b.ddHypot (b.ddRead x rx) (b.ddRead y ry)
noncomputable def ddHypotAttemptBound (b : Build) (rel : ℝ) (x y : ℚ) (rx ry : DdReading) : ℝ :=
  b.ddHypotBound rel rx.rel ry.rel (b.ddRead (x : ℝ) rx).hi (b.ddRead (y : ℝ) ry).hi (ddHypotValue b x y rx ry).hi

/-- What the tiers read of an input that is 0 or far from the least doubles is so too. -/
theorem reading_size (b : Build) {x : ℚ} {rd : Reading} (h : rd.Fits x) (x₀ : x = 0 ∨ 1 / 2 ^ 64 ≤ |(x : ℝ)|) :
    rd.double b x = 0 ∨ 1 / 2 ^ 65 ≤ |rd.double b x| := by
  obtain ⟨-, n, r₀, r₁⟩ := reading_rel b h
  have p := abs_nonneg (rd.double b x)
  have near : |rd.double b x - x| ≤ 1 / 2 ^ 50 * |rd.double b x| := n.trans (by gcongr)
  rcases x₀ with rfl | x₀
  · left
    rw [Rat.cast_zero, sub_zero] at near
    by_contra hc
    have := abs_pos.2 hc
    norm_num at near; linarith
  · right
    have : |(x : ℝ)| ≤ |rd.double b x| + |rd.double b x - x| := by
      calc |(x : ℝ)| = |rd.double b x - (rd.double b x - x)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    norm_num at near x₀ ⊢; linarith

theorem ddRead_size (b : Build) {x : ℚ} {rd : DdReading} (h : rd.Fits x) (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) :
    b.ddRead (x : ℝ) rd = ⟨0, 0⟩ ∨ 2 ^ (-299 : ℤ) ≤ |(b.ddRead (x : ℝ) rd).hi| := by
  obtain ⟨o, -, r⟩ := ddRead_near b h
  rcases x₀ with rfl | x₀
  · left
    have z := ddRead_zero b h
    have l := o.small
    rw [z, abs_zero, mul_zero] at l
    have l' : (b.ddRead ((0 : ℚ) : ℝ) rd).lo = 0 := abs_nonpos_iff.1 l
    generalize b.ddRead ((0 : ℚ) : ℝ) rd = X at *
    cases X; simp_all
  · right
    have v := o.val_le
    have a : |(x : ℝ)| ≤ |(b.ddRead (x : ℝ) rd).val| + |(b.ddRead (x : ℝ) rd).val - x| := by
      calc |(x : ℝ)| = |(b.ddRead (x : ℝ) rd).val - ((b.ddRead (x : ℝ) rd).val - x)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have e : (2 : ℝ) ^ (-299 : ℤ) ≤ 2 ^ (-1 : ℤ) * 2 ^ (-256 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have f : (2 : ℝ) ^ (-256 : ℤ) = 1 / 2 ^ 256 := by rw [zpow_neg, one_div]; rfl
    rw [f] at e
    refine e.trans ?_
    rw [U_val] at v; norm_num at r x₀ v ⊢; linarith

/-- **hypot stores the same result in every build**, for inputs that are 0 or from 2^-256 up in magnitude, and on the double
tier from 2^-64. -/
theorem hypot_determinism {o : Out} {x y : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (y₀ : y = 0 ∨ 1 / 2 ^ 256 ≤ |(y : ℝ)|)
    {near W : ℕ} (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} {rel : ℝ} (hr : 2 * U ≤ rel) {rx ry : Reading}
    (hdbl : dbl = true → o.Small ∧ rx.Fits x ∧ ry.Fits y ∧ (x = 0 ∨ 1 / 2 ^ 64 ≤ |(x : ℝ)|) ∧ (y = 0 ∨ 1 / 2 ^ 64 ≤ |(y : ℝ)|))
    {dd : Bool} {ddRel : ℝ} (hd : 13 / 2 ^ 106 ≤ ddRel) {dx dy : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ dx.Fits x ∧ dy.Fits y)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (hypotCall x y near W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (hypotFpValue b x y rx ry) (hypotFpBound b rel x y rx ry)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ b.ddAnswer o false lo hi margin (ddHypotValue b x y dx dy) (ddHypotAttemptBound b ddRel x y dx dy) = some s))
    (b₁ b₂ : Build) : (hypotCall x y near W quick).result o fast b₁ = (hypotCall x y near W quick).result o fast b₂ := by
  have nn : (0 : ℚ) ≤ x ^ 2 + y ^ 2 := by positivity
  have e : √((x : ℝ) ^ 2 + (y : ℝ) ^ 2) = √((x ^ 2 + y ^ 2 : ℚ) : ℝ) := by push_cast; rfl
  refine rootLike_determinism (c := hypotCall x y near W quick) rfl hW hf' (sqrtCore_unit nn e)
    (fun r h => by change √((x : ℝ) ^ 2 + (y : ℝ) ^ 2) = r; rw [e]; exact sqrtExact_spec nn h) hq (dbl := dbl)
    (fun h => (hdbl h).1) (fun h hz => ?_) (value := fun b => hypotFpValue b x y rx ry)
    (bound := fun b => hypotFpBound b rel x y rx ry) (fun h b => ?_) (dd := dd) (fun h => (hdd h).1)
    (ddv := fun b _ => ddHypotValue b x y dx dy) (ddb := fun b _ => ddHypotAttemptBound b ddRel x y dx dy) (fun h b _ => ?_)
    (fun b s h => ?_) b₁ b₂
  · -- not both are 0
    change 1 / 2 ^ 64 ≤ |√((x : ℝ) ^ 2 + (y : ℝ) ^ 2)|
    rw [abs_of_nonneg (sqrt_nonneg _)]
    obtain ⟨-, -, -, a, c⟩ := hdbl h
    have one : ∀ z : ℝ, 1 / 2 ^ 64 ≤ |z| → (1 / 2 ^ 64) ^ 2 ≤ z ^ 2 := fun z h => by rw [← sq_abs z]; gcongr
    refine le_sqrt_of_sq_le ?_
    rcases a with a | a
    · rcases c with c | c
      · exfalso; subst a c
        change sqrtExact (0 ^ 2 + 0 ^ 2) = none at hz
        rw [show (0 : ℚ) ^ 2 + 0 ^ 2 = 0 by norm_num, sqrtExact_zero] at hz; cases hz
      · have := one _ c; have := sq_nonneg (x : ℝ); linarith
    · have := one _ a; have := sq_nonneg (y : ℝ); linarith
  · obtain ⟨-, fx, fy, a, c⟩ := hdbl h
    obtain ⟨-, n, r₀, -⟩ := reading_rel b fx
    obtain ⟨-, m, s₀, -⟩ := reading_rel b fy
    exact hypot_kernel b hr n m r₀ s₀ (reading_size b fx a) (reading_size b fy c)
  · obtain ⟨-, fx, fy⟩ := hdd h
    obtain ⟨oX, n, -⟩ := ddRead_near b fx
    obtain ⟨oY, m, -⟩ := ddRead_near b fy
    have nonneg : ∀ rd : DdReading, (0 : ℝ) ≤ ((rd.rel : ℚ) : ℝ) := fun rd => by
      rcases rd.rel_cases with h | h <;> rw [h] <;> norm_num
    exact ddHypot_result b hd oX oY n m (nonneg _) (nonneg _) (ddRead_size b fx x₀) (ddRead_size b fy y₀)
  · rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨hb, h⟩)
    · exact .inr (.inr ⟨hb, true, h⟩)

end Libq
