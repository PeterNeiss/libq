module

public import Libq.Exp
public import Libq.Tiers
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
    · have : 3.03 / 2 ^ 106 * M ≤ 3.03 / 2 ^ 106 * 701 := by gcongr
      rw [hU] at s₁ ⊢; norm_num at *; linarith
    · rw [hU] at s₁; norm_num at s₁ ⊢; linarith
    · have := U_pos; linarith
  · obtain ⟨k₁, k₂, k₃, -⟩ := fullExp_err b r₁ X₁
    have v₀ : 0 ≤ (b.fullExp X).hi := le_trans (by positivity) k₂
    have r : 3 / 2 ^ 106 * M ≤ size.Red true * M := by gcongr
    have p₀ : (0 : ℝ) ≤ 3 / 2 ^ 106 * M := by positivity
    have p₁ : (0 : ℝ) ≤ 19.41 / 2 ^ 106 := by positivity
    refine ⟨k₁, k₂, k₃.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ v₀) le_rfl), le_trans (by positivity) s₃, ?_, K₁, by linarith⟩
    · linarith
    · norm_num at p₀ s₂ r ⊢; linarith

theorem ddExp_result (b : Build) (size : DdExpSize) {x : ℚ} (hx : |(x : ℝ)| ≤ 700) {rd : DdReading} (hrd : rd.Fits x)
    (full : Bool) : DdResult (ddExpValue b x rd full) (ddExpAttemptBound b size x rd full) (exp x) := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b hrd
  unfold ddExpAttemptBound
  dsimp only
  have hU := U_val
  have hη := η_pos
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
  have Kv : 0 ≤ K * v.hi := mul_nonneg (le_trans (by positivity) K₀) v₀.le
  -- the bound as the code rounds it
  have base : 0.999 * (K * v.hi) + 990 * η ≤ b.ddExpBound (size.Rel full) (size.Red full) X.hi v.hi := by
    unfold Machine.ddExpBound
    rw [← hM]
    have rel : 0.9999 * K - 3 * η ≤ (if size.Red full = 0 then size.Rel full else b.rnd (size.Rel full + b.prod 31 (size.Red full) M))
        ∧ 0 ≤ (if size.Red full = 0 then size.Rel full else b.rnd (size.Rel full + b.prod 31 (size.Red full) M)) := by
      split_ifs with h
      · rw [hK, h, zero_mul, add_zero]; exact ⟨by linarith, A₀⟩
      · have ft : full = true := by cases full <;> [exact absurd s₄ h; rfl]
        have M₀ : 0 ≤ M := by linarith
        have a₁ := prod_ge b 31 R₀ M₀
        have RM : 0 ≤ size.Red full * M := by positivity
        have p₀ : 0 ≤ size.Rel full + b.prod 31 (size.Red full) M := by
          have h₁ := η_le_200
          have h₂ : 19.41 / 2 ^ 106 ≤ size.Rel full := by rw [ft]; exact s₂
          have : 0 ≤ size.Red full * M * (1 - U) := by rw [hU]; linarith
          norm_num at h₁ h₂; linarith
        have a₂ := rnd_ge b p₀
        refine ⟨?_, b.rnd_nonneg p₀⟩
        rw [hK]; rw [hU] at *; linarith
    obtain ⟨e₁, e₂⟩ := rel
    set R := if size.Red full = 0 then size.Rel full else b.rnd (size.Rel full + b.prod 31 (size.Red full) M)
    have a₃ := prod_ge b 32 e₂ v₀.le
    have a₄ : (0.9999 * K - 3 * η) * v.hi ≤ R * v.hi := by gcongr
    have t₀ : (0 : ℝ) ≤ 1 / 2 ^ 500 := by positivity
    -- 3η of the relative bound is far below it
    have small : 3 * η * v.hi ≤ 1e-6 * (K * v.hi) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ v₀.le
      have h₁ := η_le_200
      norm_num at h₁ K₀; linarith
    have Rv : 0 ≤ R * v.hi := by positivity
    generalize (1 : ℝ) / 2 ^ 500 = τ at *
    have q₀ : 0 ≤ b.prod 32 R v.hi + τ := by rw [hU] at a₃; linarith
    have a₅ := rnd_ge b q₀
    rw [hU] at *; linarith
  have total := ddInputBound_ge b rd (x := X.hi) (slope := |v.hi|) (abs_nonneg _)
    (bound := b.ddExpBound (size.Rel full) (size.Red full) X.hi v.hi) (by
      have h₁ := η_le_200
      have h₂ : 1000 * η ≤ 1e-6 * K := by norm_num at h₁ K₀ ⊢; linarith
      have h₄ : 1000 * η * v.hi ≤ 1e-6 * K * v.hi := by gcongr
      rw [va]; linarith)
  rw [va] at total
  have q₀ : 0 ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| := (abs_nonneg _).trans r₂
  set ρ := ((rd.rel : ℚ) : ℝ) * |X.hi| with hρ
  have ρv : 0 ≤ ρ * v.hi := by positivity
  rw [va]
  refine ⟨k₁, by linarith, ?_⟩
  · -- e^X against the result, and the input's error
    have hi := k₁.hi_near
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
      _ ≤ _ := by linarith

/-- The quick kernel's bound as the code rounds it covers its error, and its low part's rounding. -/
theorem quickExp_bound (b : Build) {x qRel : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 700) (h₁ : 6e-20 ≤ qRel) :
    5 * U * |(b.quickExp x).lo| ≤ b.ddExpBound qRel 0 x (b.quickExp x).hi
      ∧ |(b.quickExp x).val - exp x| ≤ 1.2 * b.ddExpBound qRel 0 x (b.quickExp x).hi := by
  obtain ⟨-, -, k₃, k₄, k₅⟩ := quickExp_err b hx hx'
  have hU := U_val
  have hη := η_pos
  have tiny := tiny_η
  have v₀ : 0 < (b.quickExp x).hi := lt_of_lt_of_le (by positivity) k₃
  set v := (b.quickExp x).hi
  have q₀ : 0 ≤ qRel := by linarith
  have t₀ : (0 : ℝ) ≤ 1 / 2 ^ 500 := by positivity
  have qv : 6e-20 * v ≤ qRel * v := by gcongr
  unfold Machine.ddExpBound
  rw [ite_eq_left rfl]
  have a₁ := prod_ge b 32 q₀ v₀.le
  generalize (1 : ℝ) / 2 ^ 500 = τ at *
  have p₀ : 0 ≤ b.prod 32 qRel v + τ := by rw [hU] at a₁; linarith
  have a₂ := rnd_ge b p₀
  have low : 5 * U * |(b.quickExp x).lo| ≤ 5 * U * (8.47e-5 * v) := by have := U_pos; gcongr
  rw [hU] at *
  constructor <;> linarith

/-- `quick_kernel<fp_exp>::limit`: half a notch less the bound of a value with the high part v, and the margin. -/
def Machine.expPartsLimit {α : Type} [Field α] [LinearOrder α] (b : Machine α) (qc v : α) : α :=
  b.rnd (v * -qc + (1 / 2 - 1 / 2 ^ 40))

/-- It leaves the bound that `parts_answer` asks for, of a kernel within `K` relatively. -/
theorem partsLimit_le (b : Build) {v f qc K : ℝ} (v₀ : 0 ≤ v) (f₀ : 0 ≤ f) (f₁ : f ≤ 2 ^ 128) (K₀ : 0 ≤ K) (h : 1.07 * K * f ≤ qc) :
    b.expPartsLimit qc v ≤ 1 / 2 - 1.0002 * ((K * v + 40 * η) * f) - 1.01 / 2 ^ 41 := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1 / 2 ^ 200 := by
    have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have := tiny_η.trans this
    linarith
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
  rw [hU] at r
  norm_num at r a ηs ηf ⊢
  linarith

theorem expPartsLimit_le (b : Build) {v f qc : ℝ} (v₀ : 0 ≤ v) (f₀ : 0 ≤ f) (f₁ : f ≤ 2 ^ 128) (h : 8.99e-20 * f ≤ qc) :
    b.expPartsLimit qc v ≤ 1 / 2 - 1.0002 * ((8.4e-20 * v + 40 * η) * f) - 1.01 / 2 ^ 41 :=
  partsLimit_le b v₀ f₀ f₁ (by norm_num) (le_trans (by norm_num; linarith) h)

set_option maxHeartbeats 1000000 in
/-- **exp stores the same result in every build**, for `|x| ≤ 700`: every output whose first point past its end is at most
`2^KMax` (or that wraps, where `2^KMax` is past every result), on the tiers as in `trig_determinism`: `dbl` for the double
one, `dd` for the double-double one, and there `qk` for the quick kernel of a double, with its relative bound `qRel`, or `pk`
for its parts, where the code takes the limit from a product of e^x's high part and a constant `qc` (`expPartsLimit`).
`inside` says that this tier skips the range check. -/
theorem exp_determinism {o : Out} {x : ℚ} (hx : |(x : ℝ)| ≤ 700) {Mag E KMax W : ℕ} (hx' : |(x : ℝ)| ≤ 2 ^ Mag)
    (hE : 1 ≤ E) (hW : 16 ≤ W) (hK : o.policy = .wrap → exp x < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : ExpSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x)
    {dd : Bool} (ddSize : DdExpSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x ∧ o.factor ≤ 2 ^ ((W : ℤ) - 9) ∧ W ≤ 2 ^ 20 ∧ KMax ≤ 2 ^ 20)
    {qk : Bool} {qMargin qRel : ℝ}
    (hqk : qk = true → dd = true ∧ QuickConsts o lo hi qMargin ∧ IsDouble (x : ℝ) ∧ 6e-20 ≤ qRel)
    {pk : Bool} {qc : ℝ} (hpk : pk = true → dd = true ∧ IsDouble (x : ℝ) ∧ o.factor ≤ 2 ^ 128 ∧ 8.99e-20 * o.factor ≤ qc)
    {inside : Bool} (hin : inside = true → o.Holds (exp x))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (expCall x Mag E KMax W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (b.expValue size.N (rd.double b x)) (expAttemptBound b size x rd)).bind
          (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o inside lo hi margin (ddExpValue b x ddRd full)
          (ddExpAttemptBound b ddSize x ddRd full) = some s)
      ∨ (qk = true ∧ b.ddAnswer o inside lo hi qMargin (b.quickPair o (b.quickExp (x : ℝ)))
          (b.ddExpBound qRel 0 x (b.quickExp (x : ℝ)).hi) = some s)
      ∨ (pk = true ∧ b.partsAnswer o inside (b.expPartsLimit qc (b.quickExpParts (x : ℝ)).p) (b.quickExpParts (x : ℝ)) = some s))
    (b₁ b₂ : Build) :
    (expCall x Mag E KMax W quick).result o fast b₁ = (expCall x Mag E KMax W quick).result o fast b₂ := by
  have kernel : dbl = true → ∀ b : Build,
      KernelResult (b.expValue size.N (rd.double b x)) (expAttemptBound b size x rd) (exp x) := fun hb b => by
    obtain ⟨-, hrd⟩ := hdbl hb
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
  -- the last precision: 1.443 bits for each unit of |x|, or the step's limit, which is enough for 700
  obtain ⟨V, hV, hV'⟩ := exists_deep W (max (deepScaled Mag 1443) (2 * (64 * E)))
  have V₁ : W + 128 ≤ V := by omega
  have V₂ : 2048 ≤ V ∨ 2 ^ Mag * 1443 ≤ 1000 * V := by unfold deepScaled at hV'; split_ifs at hV' <;> omega
  -- there the core gives its stand-in, or an interval as narrow as n bits of the result
  have last : (o.decide (expCore KMax x V)).isSome ∨ ((expCore KMax x V).Holds (exp x) ∧ (expCore KMax x V).error ≠ 2 ^ 64 - 1
      ∧ exp x ≤ 2 ^ (KMax + 1)
      ∧ 2 * ((expCore KMax x V).error : ℝ) * 2 ^ (-(expCore KMax x V).scale)
        ≤ 1.5 * (4 * (V + KMax : ℕ) + 6024) * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp x) := by
    rcases expCore_spec KMax (by omega : 16 ≤ V) hx₁ with ⟨ha, -⟩ | ⟨h₁, h₂, h₃, h₅, h₄⟩
    · left; rw [ha]; simp [Out.decide]
    right
    refine ⟨h₁, h₃, h₅, ?_⟩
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
    have err : (2 * (expCore KMax x V).error : ℝ) ≤ 4 * (V + KMax : ℕ) + 6024 := by
      have : 2 * (expCore KMax x V).error ≤ 4 * (V + KMax) + 6024 := by omega
      exact_mod_cast this
    calc _ ≤ (4 * ((V + KMax : ℕ) : ℝ) + 6024) * (1.5 * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp x) := by gcongr
      _ = _ := by ring
  -- nor after the double-double one
  have narrow : dd = true → (expCall x Mag E KMax W quick).Narrow o := fun hb => by
    obtain ⟨-, -, hfac, W₁, K₁⟩ := hdd hb
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    rcases last with h | ⟨h₁, h₃, h₅, h₄⟩
    · exact .inl h
    refine .inr ⟨h₁, h₃, ?_⟩
    have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
    obtain ⟨D, hD⟩ : ∃ D, V = W + D := ⟨V - W, by omega⟩
    have grow : ∀ m : ℕ, 128 ≤ m → 4 * m + 8394632 ≤ 2 ^ (m - 100) := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [show m + 1 - 100 = m - 100 + 1 by omega, pow_succ]; omega
    have err : (4 * ((V + KMax : ℕ) : ℝ) + 6024) ≤ 2 ^ (D - 100) := by
      have h₆ := grow D (by omega)
      have : 4 * (V + KMax) + 6024 ≤ 2 ^ (D - 100) := by omega
      exact_mod_cast this
    have exps : (2 : ℝ) ^ (D - 100) * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * 2 ^ (KMax + 1) * 2 ^ ((W : ℤ) - 9) = 2 ^ (-116 : ℤ) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; push_cast; omega
    calc _ ≤ 1.5 * (4 * ((V + KMax : ℕ) : ℝ) + 6024) * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp x * o.factor := by gcongr
      _ ≤ 1.5 * 2 ^ (D - 100) * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * 2 ^ (KMax + 1) * 2 ^ ((W : ℤ) - 9) := by gcongr
      _ = 1.5 * (2 ^ (D - 100) * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * 2 ^ (KMax + 1) * 2 ^ ((W : ℤ) - 9)) := by ring
      _ ≤ _ := by rw [exps, U_val]; norm_num
  refine one_input (inRange := false) (by simp) (dbl := dbl) (fun h => (hdbl h).1)
    (value := fun b => b.expValue size.N (rd.double b x)) (bound := fun b => expAttemptBound b size x rd) kernel
    (dd := false) (lo := lo) (hi := hi) (margin := margin) (by simp)
    (ddv := fun b => ddExpValue b x ddRd) (ddb := fun b => ddExpAttemptBound b ddSize x ddRd) (by simp) (fun r h => ?_) (fun s h j hj => ?_)
    (fun hb _ b j hj => ?_) (by simp)
    (more := fun b s => (dd = true ∧ ∃ full, b.ddAnswer o inside lo hi margin (ddExpValue b x ddRd full)
          (ddExpAttemptBound b ddSize x ddRd full) = some s)
      ∨ (qk = true ∧ b.ddAnswer o inside lo hi qMargin (b.quickPair o (b.quickExp (x : ℝ)))
          (b.ddExpBound qRel 0 x (b.quickExp (x : ℝ)).hi) = some s)
      ∨ (pk = true ∧ b.partsAnswer o inside (b.expPartsLimit qc (b.quickExpParts (x : ℝ)).p) (b.quickExpParts (x : ℝ)) = some s))
    (fun b s h => ?_) (fun b s h => (hf b s h).imp id (.imp id .inr)) b₁ b₂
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
  · -- no guess after the double tier
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    rcases last with h | ⟨h₁, h₃, -, h₄⟩
    · exact h
    obtain ⟨k₁, k₂, k₃, k₄⟩ := kernel hb b
    -- n bits against an error that grows with n
    set n := V + KMax with hn
    have grow : ∀ m : ℕ, 144 ≤ m → 4 * m + 6024 ≤ 2 ^ (m - 130) := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [show m + 1 - 130 = m - 130 + 1 by omega, pow_succ]; omega
    have err : (4 * (n : ℝ) + 6024) ≤ 2 ^ (n - 130) := by exact_mod_cast grow n (by omega)
    refine decide_of_fp b (hdbl hb).1 k₁ k₂ k₃ k₄ hj h₁ h₃ (h₄.trans ?_)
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
    calc _ ≤ 1.5 * 2 ^ (n - 130) * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp x := by gcongr
      _ = 1.5 * (2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * 2 ^ (n - 130)) * exp x := by ring
      _ ≤ 1.5 * (1 / 2 ^ 138) * (B * (1 / U + 1.2)) := by rw [sc]; gcongr
      _ ≤ _ := by
        have : 1.5 * (1 / 2 ^ 138) * (1 / U + 1.2) ≤ 0.05 := by rw [U_val]; norm_num
        nlinarith
  · rcases h with ⟨h₀, full, hs⟩ | ⟨hb, hs⟩ | ⟨hb, hs⟩
    · -- the lean and the full kernel
      exact dd_answer (c := expCall x Mag E KMax W quick) hin (hdd h₀).1 (ddExp_result b ddSize hx (hdd h₀).2.1 full)
        (fun _ => narrow h₀) hs
    · -- the quick one as a pair
      obtain ⟨h₀, hc, h₁, h₂⟩ := hqk hb
      obtain ⟨k₁, k₂, -⟩ := quickExp_err b h₁ hx
      obtain ⟨k₃, k₄⟩ := quickExp_bound b h₁ hx h₂
      exact quick_answer (c := expCall x Mag E KMax W quick) hin (fun _ => narrow h₀) b hc (hdd h₀).1.lo_le (hdd h₀).1.hi_ge
        k₁ k₂ k₃ k₄ hs
    · -- and in parts
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hpk hb
      obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := quickExpParts_err b h₁ hx
      have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
      exact parts_answer (c := expCall x Mag E KMax W quick) hin (fun _ => narrow h₀) b k₁ k₂ k₃ (k₄.trans (by norm_num)) k₆
        (expPartsLimit_le b (le_trans (by positivity) k₅) f₀ h₂ h₃) hs

end Libq
