module

public import Libq.Hyperbolic
public import Libq.DDHyp

/-!
# sinh, cosh and tanh store the same result in every build

Calls of `math::sinh`, `cosh` and `tanh`, with the kernels of both tiers and the integer path: no open hypothesis.
-/

@[expose] public section

namespace Libq
open Real

theorem hyp_move (cosine : Bool) {a x d : ℝ} (h : |a - x| ≤ d) (hd : d ≤ 1 / 1000) :
    |hyp cosine a - hyp cosine x| ≤ cosh a * (1.001 * d) := by
  have m₁ := exp_mul_move (c := 1) zero_le_one le_rfl h hd
  have m₂ := exp_mul_move (c := 1) (x := -x) (x' := -a) zero_le_one le_rfl (by rw [← abs_neg]; convert h using 2; ring) hd
  simp only [one_mul] at m₁ m₂
  unfold hyp
  split_ifs
  · rw [cosh_eq, cosh_eq, show (exp a + exp (-a)) / 2 - (exp x + exp (-x)) / 2 = ((exp a - exp x) + (exp (-a) - exp (-x))) / 2 by ring,
      abs_div, abs_two]
    linarith [abs_add_le (exp a - exp x) (exp (-a) - exp (-x))]
  · rw [sinh_eq, sinh_eq, cosh_eq, show (exp a - exp (-a)) / 2 - (exp x - exp (-x)) / 2 = ((exp a - exp x) - (exp (-a) - exp (-x))) / 2 by ring,
      abs_div, abs_two]
    linarith [abs_sub (exp a - exp x) (exp (-a) - exp (-x))]

theorem cosh_le_hyp (cosine : Bool) (x : ℝ) : cosh x ≤ |hyp cosine x| + 1 := by
  unfold hyp
  split_ifs
  · linarith [le_abs_self (cosh x)]
  · have h := cosh_sq x
    have c := cosh_pos x
    have s := abs_nonneg (sinh x)
    rw [← sq_abs (sinh x)] at h
    nlinarith

theorem tanh_move {a x d : ℝ} (h : |a - x| ≤ d) (hd : d ≤ 1 / 1000) : |tanh a - tanh x| ≤ 1.001 * d := by
  have e : tanh a - tanh x = sinh (a - x) / (cosh a * cosh x) := by
    have := cosh_pos a; have := cosh_pos x
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_sub]; field_simp
  have c₁ := one_le_cosh a
  have c₂ := one_le_cosh x
  have c : 1 ≤ cosh a * cosh x := by nlinarith
  have s : |sinh (a - x)| ≤ 1.001 * d := by
    have m₁ := abs_exp_sub_one_le (h.trans hd)
    have m₂ := abs_exp_sub_one_le (d := -(a - x)) (by rw [abs_neg]; exact h.trans hd)
    rw [abs_neg] at m₂
    rw [sinh_eq, show (exp (a - x) - exp (-(a - x))) / 2 = ((exp (a - x) - 1) - (exp (-(a - x)) - 1)) / 2 by ring, abs_div, abs_two]
    linarith [abs_sub (exp (a - x) - 1) (exp (-(a - x)) - 1)]
  rw [e, abs_div, abs_of_pos (by linarith : 0 < cosh a * cosh x)]
  exact (div_le_self (abs_nonneg _) c).trans s

/-! ## The double tier -/

/-- `Rel·|v| + Abs + tiny`. -/
def Machine.hypBound {α : Type} [Field α] [LinearOrder α] (b : Machine α) (Rel Abs v : α) : α :=
  b.rnd (b.rnd (b.prod 13 Rel |v| + Abs) + 1 / 2 ^ 500)

theorem hypBound_ge (b : Build) {Rel Abs : ℝ} (v : ℝ) (hR : 0 ≤ Rel) (hA : U ≤ Abs) :
    2 ^ (-500 : ℤ) ≤ b.hypBound Rel Abs v ∧ 0.9999 * (Rel * |v| + Abs) + 980 * η ≤ b.hypBound Rel Abs v := by
  have hη := η_pos
  have tiny := tiny_η
  have v₀ := abs_nonneg v
  have U₀ := U_pos
  have Rv : 0 ≤ Rel * |v| := by positivity
  have p₁ := prod_ge b 13 hR v₀
  have p₀ : 0 ≤ b.prod 13 Rel |v| := by
    unfold Machine.prod; split_ifs
    · exact Rv
    · exact b.rnd_nonneg Rv
  have s₀ : 0 ≤ b.prod 13 Rel |v| + Abs := by linarith
  have s₁ := rnd_ge b s₀
  have s₂ := b.rnd_nonneg s₀
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  unfold Machine.hypBound
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by rw [e]; linarith)
  · have t₀ : (0 : ℝ) ≤ 1 / 2 ^ 500 := by positivity
    generalize (1 : ℝ) / 2 ^ 500 = τ at *
    have r := rnd_ge b (by linarith : 0 ≤ b.rnd (b.prod 13 Rel |v| + Abs) + τ)
    rw [U_val] at *; linarith

/-- sinh or cosh from a value within 1.187 of its bound, and the input's rounding times |v| + 1. -/
theorem hyp_fp (b : Build) (cosine : Bool) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) {v B : ℝ} (hv : IsDouble v) (hB : IsDouble B)
    (h₀ : 2 ^ (-500 : ℤ) ≤ B) (hU : U * |v| ≤ B) (hx : |rd.double b x| ≤ 1100) (close : |v - hyp cosine (rd.double b x)| ≤ 1.187 * B) :
    KernelResult v (b.fpInputBound rd B (rd.double b x) (b.rnd (|v| + 1))) (hyp cosine x) := by
  have hη := η_pos
  have v₀ := abs_nonneg v
  have s := b.rnd_err (|v| + 1)
  rw [abs_of_pos (by linarith : 0 < |v| + 1)] at s
  obtain ⟨s₁, s₂⟩ := abs_le.1 s
  have small : 8000 * η ≤ B := by
    refine le_trans ?_ h₀
    calc 8000 * η ≤ 2 ^ (13 : ℤ) * 2 ^ (-1075 : ℤ) := by unfold η; gcongr; norm_num
      _ ≤ _ := by rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have B₀ : 0 < B := by linarith
  have ηU : η ≤ 1 / 1000000 * U * U := by have := Build.η_le_U; linarith
  have ηv : η * |v| ≤ 1 / 1000000 * (U * |v|) := by
    have u₁ : U ≤ 1 := by rw [U_val]; norm_num
    have u₀ := U_pos
    calc η * |v| ≤ 1 / 1000000 * U * U * |v| := by gcongr
      _ ≤ 1 / 1000000 * U * 1 * |v| := by gcongr
      _ = _ := by ring
  have η₁ : η * η ≤ 1 * η := by gcongr; have := Build.η_le_U; rw [U_val] at this; norm_num at this; linarith
  refine fp_result b (f := hyp cosine) hrd hv hB h₀ hU (b.rnd_nonneg (by linarith)) ?_ close (fun near => ?_)
  · calc _ ≤ η * (|v| + 1 + (U * (|v| + 1) + η)) := by gcongr; linarith
      _ = (1 + U) * (η * |v|) + (1 + U) * η + η * η := by ring
      _ ≤ _ := by rw [U_val] at *; linarith
  · set X := 1 / 2 ^ 50 * |rd.double b x|
    have X₀ : 0 ≤ X := by positivity
    have X₁ : X ≤ 1 / 10 ^ 12 := by
      change 1 / 2 ^ 50 * |rd.double b x| ≤ _
      calc _ ≤ 1 / 2 ^ 50 * (1100 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    refine (hyp_move cosine near (X₁.trans (by norm_num))).trans ?_
    have c := cosh_le_hyp cosine (rd.double b x)
    have d := abs_sub_abs_le_abs_sub (hyp cosine (rd.double b x)) v
    rw [abs_sub_comm (hyp cosine _)] at d
    have up : cosh (rd.double b x) ≤ 1.0001 * b.rnd (|v| + 1) + 1.188 * B := by rw [U_val] at *; linarith
    have r₀ := b.rnd_nonneg (by linarith : 0 ≤ |v| + 1)
    have XB : X * B ≤ 1 / 10 ^ 12 * B := by gcongr
    calc _ ≤ (1.0001 * b.rnd (|v| + 1) + 1.188 * B) * (1.001 * X) := by gcongr
      _ = 1.0011001 * (X * b.rnd (|v| + 1)) + 1.189188 * (X * B) := by ring
      _ ≤ _ := by have : 0 ≤ X * b.rnd (|v| + 1) := by positivity
                  linarith

/-- The sizes of `exp_k`'s hyperbolics at the output's target, and their constants. `sharp` says which form sinh takes. -/
structure HypSize where
  N : ℕ
  NS : ℕ
  sharp : Bool
  SinhRel : ℝ
  SinhAbs : ℝ
  CoshRel : ℝ
  TanhRel : ℝ
  TanhAbs : ℝ
  h₁ : 4 ≤ N
  h₂ : N ≤ 13
  hSharp : sharp = true → 6 ≤ NS ∧ NS ≤ 9 ∧ ((sinhPolyRel NS : ℚ) : ℝ) ≤ 1.001 * SinhRel
    ∧ ((expRel N : ℚ) : ℝ) * 5 / 3 + U * 4 / 3 ≤ 1.001 * SinhRel
  hPlain : sharp = false → ((expRel N : ℚ) : ℝ) + 2 * U ≤ 1.001 * SinhRel ∧ ((expRel N : ℚ) : ℝ) + U ≤ 1.001 * SinhAbs
  hCosh : ((expRel N : ℚ) : ℝ) + 2 * U ≤ 1.001 * CoshRel
  hTanh : ((expRel N : ℚ) : ℝ) + 3 * U ≤ 1.001 * TanhRel ∧ ((expRel N : ℚ) : ℝ) ≤ 1.001 * TanhAbs

theorem HypSize.rel (size : HypSize) : 1.5 * U ≤ ((expRel size.N : ℚ) : ℝ) ∧ ((expRel size.N : ℚ) : ℝ) ≤ 0.0002 := by
  obtain ⟨-, f₁, f₂⟩ := expRel_facts size.h₁ size.h₂
  have f₁ := (Rat.cast_le (K := ℝ)).2 f₁
  have f₂ := (Rat.cast_le (K := ℝ)).2 f₂
  push_cast at f₁ f₂
  rw [u_cast] at f₁
  constructor <;> linarith

/-- `exp_k::sinh` and `cosh`. -/
noncomputable def hypValue (b : Build) (size : HypSize) (cosine : Bool) (x : ℝ) : ℝ :=
  if cosine then b.coshValue size.N x else if size.sharp then b.sinhSharp size.N size.NS x else b.sinhPlain size.N x
noncomputable def hypAttemptBound (b : Build) (size : HypSize) (cosine : Bool) (x : ℚ) (rd : Reading) : ℝ :=
  let v := hypValue b size cosine (rd.double b x)
  b.fpInputBound rd (if cosine then b.expBound size.CoshRel |v| else if size.sharp then b.expBound size.SinhRel |v|
    else b.hypBound size.SinhRel size.SinhAbs v) (rd.double b x) (b.rnd (|v| + 1))

theorem hyp_kernel (b : Build) (size : HypSize) (cosine : Bool) {x : ℚ} (hx : |(x : ℝ)| ≤ 700) {rd : Reading} (hrd : rd.Fits x) :
    KernelResult (hypValue b size cosine (rd.double b x)) (hypAttemptBound b size cosine x rd) (hyp cosine x) := by
  obtain ⟨d, r⟩ := reading_le b hrd hx
  have r : |rd.double b x| ≤ 701 := by linarith
  obtain ⟨f₁, f₂⟩ := size.rel
  have hη := η_pos
  have U₀ := U_pos
  have Us : U ≤ 1e-9 := by rw [U_val]; norm_num
  have f₀ : 0 ≤ ((expRel size.N : ℚ) : ℝ) := by linarith
  obtain ⟨c₁, c₂⟩ := coshValue_err b size.h₁ size.h₂ d r
  unfold hypAttemptBound hypValue
  dsimp only
  cases cosine
  · simp only [Bool.false_eq_true, ite_false]
    cases hs : size.sharp
    · -- the plain form
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨g₁, g₂⟩ := size.hPlain hs
      set R := ((expRel size.N : ℚ) : ℝ)
      set v := b.sinhPlain size.N (rd.double b x)
      have v₀ := abs_nonneg v
      have R₀ : 2 * U ≤ size.SinhRel := by linarith
      obtain ⟨t₁, t₂⟩ := hypBound_ge b v (by linarith : 0 ≤ size.SinhRel) (by linarith : U ≤ size.SinhAbs)
      have Rv : 2 * U * |v| ≤ size.SinhRel * |v| := by gcongr
      have Uv : 0 ≤ U * |v| := by positivity
      refine hyp_fp b false hrd (b.rnd_double _) (b.rnd_double _) t₁ (by linarith) (by linarith) ?_
      have c := cosh_le_hyp false (rd.double b x)
      change _ ≤ |sinh _| + 1 at c
      change |v - sinh _| ≤ _
      set s := |sinh (rd.double b x)|
      have s₀ : 0 ≤ s := abs_nonneg _
      have e : s ≤ |v| + |v - sinh (rd.double b x)| := by
        calc s = |v - (v - sinh (rd.double b x))| := by change |sinh _| = _; congr 1; ring
          _ ≤ _ := abs_sub _ _
      have m₁ : (1.17 * R + U) * cosh (rd.double b x) ≤ (1.17 * R + U) * (s + 1) := by gcongr
      have m₂ : (1.17 * R + 2 * U) * s ≤ 0.0003 * s := by gcongr; linarith
      have m₃ : s ≤ 1.0004 * |v| + 0.0004 := by
        have : 1.17 * R + U ≤ 0.0003 := by linarith
        have : η ≤ 1e-9 := by have := η_le_200; norm_num at this ⊢; linarith
        linarith
      have m₄ : (1.17 * R + 2 * U) * s ≤ (1.17 * R + 2 * U) * (1.0004 * |v| + 0.0004) := by gcongr
      have m₅ : (R + 2 * U) * |v| ≤ 1.001 * size.SinhRel * |v| := by gcongr
      have : 0 ≤ R * |v| := by positivity
      linarith
    · simp only [ite_true]
      obtain ⟨n₁, n₂, g₁, g₂⟩ := size.hSharp hs
      have c₃ := sinhSharp_err b size.h₁ size.h₂ n₁ n₂ d r
      set R := ((expRel size.N : ℚ) : ℝ)
      set v := b.sinhSharp size.N size.NS (rd.double b x)
      have v₀ := abs_nonneg v
      have R₀ : 2 * U ≤ size.SinhRel := by linarith
      have hm : max (1.1 * ((sinhPolyRel size.NS : ℚ) : ℝ)) (1.17 * R * 1.6684 + 1.3344 * U) ≤ 1.174 * size.SinhRel :=
        max_le (by linarith) (by linarith)
      obtain ⟨t₁, -⟩ := expBound_ge b (by linarith : 0 ≤ size.SinhRel) v₀
      have t₂ := relTiny_ge b 10 (by linarith : 0 ≤ size.SinhRel) v₀
      change _ ≤ b.expBound size.SinhRel |v| at t₂
      have Rv : 2 * U * |v| ≤ size.SinhRel * |v| := by gcongr
      have Uv : 0 ≤ U * |v| := by positivity
      have vd : IsDouble v := by
        change IsDouble (b.sinhSharp _ _ _)
        unfold Machine.sinhSharp Machine.sinhSeries Machine.sinhPlain
        dsimp only
        split_ifs <;> first | exact b.rnd_double _ | exact (b.rnd_double _).neg
      refine hyp_fp b false hrd vd (b.rnd_double _) t₁ (by linarith) (by linarith) ?_
      change |v - sinh _| ≤ _
      set s := |sinh (rd.double b x)|
      have s₀ : 0 ≤ s := abs_nonneg _
      have e : s ≤ |v| + |v - sinh (rd.double b x)| := by
        calc s = |v - (v - sinh (rd.double b x))| := by change |sinh _| = _; congr 1; ring
          _ ≤ _ := abs_sub _ _
      have K₁ : max (1.1 * ((sinhPolyRel size.NS : ℚ) : ℝ)) (1.17 * R * 1.6684 + 1.3344 * U) ≤ 0.0004 := by
        have h := (Rat.cast_le (K := ℝ)).2 (sinhPolyRel_le n₁ n₂)
        push_cast at h
        exact max_le (by norm_num at h ⊢; linarith) (by linarith)
      have K₀ : 0 ≤ max (1.1 * ((sinhPolyRel size.NS : ℚ) : ℝ)) (1.17 * R * 1.6684 + 1.3344 * U) :=
        le_max_of_le_right (by positivity)
      set K := max (1.1 * ((sinhPolyRel size.NS : ℚ) : ℝ)) (1.17 * R * 1.6684 + 1.3344 * U)
      have Ks : K * s ≤ 0.0004 * s := by gcongr
      have m₃ : s ≤ 1.0005 * |v| + 4 * η := by linarith
      have m₄ : K * s ≤ K * (1.0005 * |v| + 4 * η) := by gcongr
      have m₅ : K * |v| ≤ 1.174 * size.SinhRel * |v| := by gcongr
      have m₆ : K * η ≤ 0.0004 * η := by gcongr
      linarith
  · simp only [ite_true]
    have g := size.hCosh
    set R := ((expRel size.N : ℚ) : ℝ)
    set v := b.coshValue size.N (rd.double b x)
    have v₀ := abs_nonneg v
    have R₀ : 2 * U ≤ size.CoshRel := by linarith
    obtain ⟨t₁, -⟩ := expBound_ge b (by linarith : 0 ≤ size.CoshRel) v₀
    have t₂ := relTiny_ge b 10 (by linarith : 0 ≤ size.CoshRel) v₀
    change _ ≤ b.expBound size.CoshRel |v| at t₂
    have Rv : 2 * U * |v| ≤ size.CoshRel * |v| := by gcongr
    have Uv : 0 ≤ U * |v| := by positivity
    refine hyp_fp b true hrd (b.rnd_double _) (b.rnd_double _) t₁ (by linarith) (by linarith) ?_
    change |v - cosh _| ≤ _
    have C₁ := one_le_cosh (rd.double b x)
    set C := cosh (rd.double b x)
    have e := neg_abs_le (v - C)
    have l := le_abs_self v
    have m₂ : (1.17 * R + 2 * U) * C ≤ 0.0003 * C := by gcongr; linarith
    have ηs : η ≤ 1e-9 := by have := η_le_200; norm_num at this ⊢; linarith
    have m₃ : C ≤ 1.0004 * |v| := by linarith
    have m₄ : (1.17 * R + 2 * U) * C ≤ (1.17 * R + 2 * U) * (1.0004 * |v|) := by gcongr
    have m₅ : (R + 2 * U) * |v| ≤ 1.001 * size.CoshRel * |v| := by gcongr
    have : 0 ≤ R * |v| := by positivity
    linarith

/-- `exp_k::tanh`'s bound, and the input's rounding. -/
noncomputable def tanhAttemptBound (b : Build) (size : HypSize) (x : ℚ) (rd : Reading) : ℝ :=
  b.fpInputBound rd (b.hypBound size.TanhRel size.TanhAbs (b.tanhValue size.N (rd.double b x))) (rd.double b x) 1

theorem tanh_kernel (b : Build) (size : HypSize) {x : ℚ} (hx : |(x : ℝ)| ≤ 300) {rd : Reading} (hrd : rd.Fits x) :
    KernelResult (b.tanhValue size.N (rd.double b x)) (tanhAttemptBound b size x rd) (tanh x) := by
  obtain ⟨d, r⟩ := reading_le b hrd hx
  obtain ⟨f₁, f₂⟩ := size.rel
  obtain ⟨g₁, g₂⟩ := size.hTanh
  have hη := η_pos
  have U₀ := U_pos
  obtain ⟨c₁, c₂⟩ := tanhValue_err b size.h₁ size.h₂ d (by linarith)
  set R := ((expRel size.N : ℚ) : ℝ)
  unfold tanhAttemptBound
  set v := b.tanhValue size.N (rd.double b x)
  have v₀ := abs_nonneg v
  obtain ⟨t₁, t₂⟩ := hypBound_ge b v (by linarith : 0 ≤ size.TanhRel) (by linarith : U ≤ size.TanhAbs)
  have Rv : 4 * U * |v| ≤ size.TanhRel * |v| := by gcongr; linarith
  have Uv : 0 ≤ U * |v| := by positivity
  have small : 1000 * η ≤ b.hypBound size.TanhRel size.TanhAbs v :=
    (Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))).trans t₁
  refine fp_result b (f := tanh) hrd (b.rnd_double _) (b.rnd_double _) t₁ (by linarith) zero_le_one (by linarith) (by linarith)
    (fun near => (tanh_move near ?_).trans ?_)
  · calc _ ≤ 1 / 2 ^ 50 * (1.001 * 300 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have : 0 ≤ 1 / 2 ^ 50 * |rd.double b x| := by positivity
    linarith

/-! ## The double-double tier -/

/-- The constants of both sets' bounds: those of exp, the double of 36·U² and 1 + 2^-40. -/
structure DdHypSize where
  exp : DdExpSize
  C : ℝ
  K : ℝ
  hC : 26 / 2 ^ 106 ≤ C
  hK : 1 ≤ K

/-- The relative bound as the code rounds it. -/
theorem ddHypRel_ge (b : Build) {Rel Red C K M : ℝ} (h₁ : 0 ≤ Rel) (h₂ : 0 ≤ Red) (hC : 26 / 2 ^ 106 ≤ C) (hK : 1 ≤ K) :
    0.999 * (Rel + Red * max 1 |M| + C) ≤ b.rnd (b.rnd (b.ddExpRel Rel Red M + C) * K) := by
  have hη := η_pos
  have hη' := η_le_200
  have M₀ : 0 ≤ max 1 |M| := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨e₁, e₂⟩ := relPart_ge b h₁ h₂ M₀
  change _ ≤ b.ddExpRel Rel Red M at e₁
  change 0 ≤ b.ddExpRel Rel Red M at e₂
  have C₀ : 0 ≤ C := le_trans (by positivity) hC
  have RM : 0 ≤ Rel + Red * max 1 |M| := by positivity
  have big : 1000 * η ≤ 1e-6 * C := by norm_num at hη' hC ⊢; linarith
  have s₀ : 0 ≤ b.ddExpRel Rel Red M + C := by linarith
  have a₁ := rnd_ge b s₀
  have a₂ := b.rnd_nonneg s₀
  have a₃ : b.rnd (b.ddExpRel Rel Red M + C) * 1 ≤ b.rnd (b.ddExpRel Rel Red M + C) * K := by gcongr
  have a₄ := rnd_ge b (mul_nonneg a₂ (by linarith : 0 ≤ K))
  have a₅ : b.rnd (b.ddExpRel Rel Red M + C) * 1 * (1 - U) ≤ b.rnd (b.ddExpRel Rel Red M + C) * K * (1 - U) := by
    gcongr; rw [U_val]; norm_num
  generalize b.rnd (b.ddExpRel Rel Red M + C) * K = t at *
  rw [U_val] at *; linarith

noncomputable def ddHypValue (b : Build) (cosine : Bool) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ :=
  b.ddHyp (b.ddExpK full) cosine (b.ddRead x rd)
noncomputable def ddHypAttemptBound (b : Build) (size : DdHypSize) (cosine : Bool) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead x rd
  let v := ddHypValue b cosine x rd full
  b.ddInputBound rd (b.ddHypBound cosine (size.exp.Rel full) (size.exp.Red full) size.C size.K X.hi v.hi) X.hi (b.rnd (|v.hi| + 1))

theorem DdExpSize.nonneg (size : DdExpSize) (full : Bool) : 0 ≤ size.Rel full ∧ 0 ≤ size.Red full := by
  have := U_pos
  cases full
  · exact ⟨le_trans (by positivity) size.hLean, size.hZero.ge⟩
  · exact ⟨le_trans (by positivity) size.hFull, le_trans (by positivity) size.hRed⟩

theorem ddRead_hi (b : Build) {x : ℚ} {rd : DdReading} (hrd : rd.Fits x) {M : ℝ} (hx : |(x : ℝ)| ≤ M) (hM : M ≤ 1000) :
    (b.ddRead (x : ℝ) rd).Ok ∧ |(b.ddRead (x : ℝ) rd).hi| ≤ M + 0.1 ∧ |(x : ℝ)| ≤ |(b.ddRead (x : ℝ) rd).hi| + 0.1
      ∧ ((rd.rel : ℚ) : ℝ) * |(b.ddRead (x : ℝ) rd).hi| ≤ 1e-20 := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b hrd
  set X := b.ddRead (x : ℝ) rd
  have h₁ := r₁.hi_le
  have h₂ := abs_sub_abs_le_abs_sub X.val (x : ℝ)
  have h₃ : 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ 37.5 / 2 ^ 106 * 1000 := by gcongr; linarith
  have h₄ := abs_sub_abs_le_abs_sub (x : ℝ) X.val
  have h₅ := r₁.val_le
  rw [abs_sub_comm] at h₄
  rw [U_val] at h₁ h₅
  have top : |X.hi| ≤ M + 0.1 := by norm_num at h₃ ⊢; linarith
  refine ⟨r₁, top, by norm_num at h₃ ⊢; linarith, ?_⟩
  rcases rd.rel_cases with h | h
  · rw [h]; norm_num
  · rw [h]
    calc _ ≤ 1 / (2 : ℝ) ^ 100 * 1001 := by gcongr; linarith
      _ ≤ _ := by norm_num

theorem ddHyp_result (b : Build) (size : DdHypSize) (cosine : Bool) {x : ℚ} (hx : |(x : ℝ)| ≤ 278) {rd : DdReading}
    (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddHypValue b cosine x rd full) (ddHypAttemptBound b size cosine x rd full) (hyp cosine x) := by
  obtain ⟨r₁, r₂, -, r₄⟩ := ddRead_hi b hrd hx (by norm_num)
  have hη := η_pos
  have hη' := η_le_200
  obtain ⟨p₁, p₂⟩ := size.exp.nonneg full
  obtain ⟨v₁, v₂⟩ := ddHyp_err b size.exp full cosine r₁ (by linarith)
  have rel := ddHypRel_ge b (M := (b.ddRead (x : ℝ) rd).hi) p₁ p₂ size.hC size.hK
  unfold ddHypAttemptBound ddHypValue
  dsimp only
  set X := b.ddRead (x : ℝ) rd
  set v := b.ddHyp (b.ddExpK full) cosine X
  set K := size.exp.Rel full + size.exp.Red full * max 1 |X.hi| with hK
  have K₀ : 0 ≤ K := by have : 0 ≤ max 1 |X.hi| := le_trans zero_le_one (le_max_left _ _)
                        positivity
  have K₁ : K ≤ 1e-5 := by
    obtain ⟨t₁, t₂⟩ := size.exp.top full
    have : size.exp.Red full * max 1 |X.hi| ≤ 1 / 10 ^ 9 * 701 :=
      mul_le_mul t₂ (max_le (by norm_num) (by linarith)) (le_trans zero_le_one (le_max_left _ _)) (by norm_num)
    rw [hK]; norm_num at t₁ this ⊢; linarith
  have C₁ := one_le_cosh X.val
  set A := (1.0104 * K + 24.5 / 2 ^ 106) * cosh X.val with hA
  have A₀ : 0 ≤ A := by positivity
  have A₁ : A ≤ 1.2e-5 * cosh X.val := by rw [hA]; gcongr; norm_num at K₁ ⊢; linarith
  -- cosh against the value
  have c₁ := cosh_le_hyp cosine X.val
  have c₂ := abs_sub_abs_le_abs_sub (hyp cosine X.val) v.val
  rw [abs_sub_comm (hyp cosine X.val)] at c₂
  have c₃ := v₁.val_le
  rw [U_val] at c₃
  have s := b.rnd_err (|v.hi| + 1)
  have V₀ := abs_nonneg v.hi
  rw [abs_of_pos (by linarith : 0 < |v.hi| + 1), U_val] at s
  obtain ⟨s₁, s₂⟩ := abs_le.1 s
  have ηs : η ≤ 1e-9 := by norm_num at hη' ⊢; linarith
  have slope : 0.9999 * cosh X.val ≤ b.rnd (|v.hi| + 1) := by linarith
  have slope₀ : 0 ≤ b.rnd (|v.hi| + 1) := b.rnd_nonneg (by linarith)
  -- the bound
  have factor : 0.9999 * cosh X.val ≤ if cosine then v.hi else b.rnd (|v.hi| + 1) := by
    split_ifs with hc
    · have v₂' : |v.val - cosh X.val| ≤ A := by simpa [hyp, hc] using v₂
      have h₁ := (abs_le.1 v₂').1
      have h₂ := v₁.hi_near
      rw [abs_of_pos (by linarith : 0 < v.val), U_val] at h₂
      linarith [(abs_le.1 h₂).1]
    · exact slope
  have bound : 0.998 * (K + size.C) * cosh X.val + 990 * η
      ≤ b.ddHypBound cosine (size.exp.Rel full) (size.exp.Red full) size.C size.K X.hi v.hi := by
    have KC : 0 ≤ K + size.C := add_nonneg K₀ (le_trans (by positivity) size.hC)
    have t := relTiny_ge b 37 (le_trans (by positivity) rel) (le_trans (by positivity) factor)
    refine le_trans ?_ t
    have := mul_le_mul rel factor (by positivity) (le_trans (by positivity) rel)
    have : 0 ≤ (K + size.C) * cosh X.val := by positivity
    linarith
  have BA : 0.98 * A ≤ b.ddHypBound cosine (size.exp.Rel full) (size.exp.Red full) size.C size.K X.hi v.hi := by
    refine le_trans ?_ (le_trans (by linarith) bound : 0.998 * (K + size.C) * cosh X.val ≤ _)
    rw [hA, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have := size.hC
    norm_num at this ⊢; linarith
  refine dd_result b (f := hyp cosine) hrd v₁ A₀ v₂ BA slope₀ ?_ (fun near => ?_)
  · refine le_trans ?_ (le_trans (by linarith) bound : 0.998 * (K + size.C) * cosh X.val ≤ _)
    have up : 1 + b.rnd (|v.hi| + 1) ≤ 5 * cosh X.val := by
      have a₁ : |hyp cosine X.val| ≤ cosh X.val := by
        unfold hyp; split_ifs
        · rw [abs_of_pos (cosh_pos _)]
        · rw [abs_sinh, ← cosh_abs]; exact (sinh_lt_cosh _).le
      have a₂ := abs_sub_abs_le_abs_sub v.val (hyp cosine X.val)
      have a₃ := v₁.hi_le
      rw [U_val] at a₃
      linarith
    calc _ ≤ 500 * η * (5 * cosh X.val) := by gcongr
      _ = 2500 * η * cosh X.val := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have := size.hC
        norm_num at hη' this ⊢; linarith
  · refine (hyp_move cosine near (r₄.trans (by norm_num))).trans ?_
    have ρ₀ := (abs_nonneg _).trans near
    set ρ := ((rd.rel : ℚ) : ℝ) * |X.hi|
    calc _ ≤ (1.0002 * b.rnd (|v.hi| + 1)) * (1.001 * ρ) := by gcongr; linarith
      _ = 1.0012002 * (ρ * b.rnd (|v.hi| + 1)) := by ring
      _ ≤ _ := by have : 0 ≤ ρ * b.rnd (|v.hi| + 1) := by positivity
                  linarith

noncomputable def ddTanhValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ := b.ddTanh (b.ddExpK full) (b.ddRead x rd)
noncomputable def ddTanhAttemptBound (b : Build) (size : DdHypSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead x rd
  b.ddInputBound rd (b.ddTanhBound (size.exp.Rel full) (size.exp.Red full) size.C size.K X.hi) X.hi 1

theorem ddTanh_result (b : Build) (size : DdHypSize) {x : ℚ} (hx : |(x : ℝ)| ≤ 300) {rd : DdReading}
    (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddTanhValue b x rd full) (ddTanhAttemptBound b size x rd full) (tanh x) := by
  obtain ⟨r₁, r₂, -, r₄⟩ := ddRead_hi b hrd hx (by norm_num)
  have hη := η_pos
  have hη' := η_le_200
  obtain ⟨p₁, p₂⟩ := size.exp.nonneg full
  obtain ⟨v₁, v₂⟩ := ddTanh_err b size.exp full r₁ (by linarith)
  unfold ddTanhAttemptBound ddTanhValue
  dsimp only
  set X := b.ddRead (x : ℝ) rd
  have M₀ : 0 ≤ max 1 |2 * X.hi| := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨e₁, e₂⟩ := relPart_ge b p₁ p₂ M₀
  change _ ≤ b.ddExpRel _ _ (2 * X.hi) at e₁
  change 0 ≤ b.ddExpRel _ _ (2 * X.hi) at e₂
  set K := size.exp.Rel full + size.exp.Red full * max 1 |2 * X.hi|
  have K₀ : 0 ≤ K := by positivity
  have hC := size.hC
  have C₀ : 0 ≤ size.C := le_trans (by positivity) hC
  have big : 1000 * η ≤ 1e-6 * size.C := by norm_num at hη' hC ⊢; linarith
  have bound : 0.999 * (K / 2 + size.C) ≤ b.ddTanhBound (size.exp.Rel full) (size.exp.Red full) size.C size.K X.hi := by
    unfold Machine.ddTanhBound
    have a₁ := prod_ge b 38 e₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    set R := b.ddExpRel (size.exp.Rel full) (size.exp.Red full) (2 * X.hi)
    have s₀ : 0 ≤ b.prod 38 R (1 / 2) + size.C := by rw [U_val] at a₁; linarith
    have a₂ := rnd_ge b s₀
    have a₃ := b.rnd_nonneg s₀
    have a₄ := rnd_ge b (mul_nonneg a₃ (by linarith [size.hK] : 0 ≤ size.K))
    have a₅ : b.rnd (b.prod 38 R (1 / 2) + size.C) * 1 * (1 - U) ≤ b.rnd (b.prod 38 R (1 / 2) + size.C) * size.K * (1 - U) := by
      gcongr
      · rw [U_val]; norm_num
      · exact size.hK
    generalize b.rnd (b.prod 38 R (1 / 2) + size.C) * size.K = t at *
    rw [U_val] at *; linarith
  refine dd_result b (f := tanh) hrd v₁ (by positivity) v₂ ?_ zero_le_one (by linarith) (fun near => ?_)
  · norm_num at hC ⊢; linarith
  · refine (tanh_move near (r₄.trans (by norm_num))).trans ?_
    have ρ₀ := (abs_nonneg _).trans near
    linarith [(by positivity : 0 ≤ 0.506 * K + 25.8 / 2 ^ 106)]

/-! ## Determinism -/

/-- The calls. 0 is the only exact argument. -/
noncomputable def hypCall (cosine : Bool) (x : ℚ) (E KMax W : ℕ) (quick : ℕ → Quick) : Call where
  y := hyp cosine x
  exact := if x = 0 then some (if cosine then 1 else 0) else none
  steps := steps (hypCore cosine KMax x) quick (precisions W ((if cosine then 2 else 3) * (64 * E)))
noncomputable def tanhCall (x : ℚ) (Mag E W : ℕ) (quick : ℕ → Quick) : Call where
  y := tanh x
  exact := if x = 0 then some 0 else none
  steps := steps (tanhCore x) quick (precisions W (max (deepScaled Mag 2886) (3 * (64 * E))))

/-- The stand-in below the output. -/
theorem standIn_store_neg {o : Out} {KMax : ℕ} {y : ℝ} (hK : o.policy = .wrap → -2 ^ KMax < y)
    (hK' : o.policy ≠ .wrap → o.index (-2 ^ KMax) ≤ (o.first : ℝ) - 1) (h : y ≤ -2 ^ KMax) :
    o.store (o.exactIndex (-1) (-(KMax + 2 : ℤ))) = o.correct y := by
  have hw : o.policy ≠ .wrap := fun hw => absurd (hK hw) (not_lt.2 h)
  have first := hK' hw
  have past : ∀ y : ℝ, y ≤ -2 ^ KMax → round o.mode (o.index y) < o.first := fun y hy => by
    have h₁ := round_mono o.mode ((o.index_mono hy).trans first)
    have h₂ := round_int o.mode (o.first - 1)
    push_cast at h₂
    rw [h₂] at h₁; omega
  have p₁ := past _ h
  have p₂ : o.exactIndex (-1) (-(KMax + 2 : ℤ)) < o.first := by
    rw [o.exactIndex_eq]
    refine past _ ?_
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg, neg_le_neg_iff]
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  unfold Out.correct Out.store
  rw [ite_eq_left p₂, ite_eq_left p₁]
  cases hp : o.policy <;> simp_all

/-- A value other than 0 is at least its argument's least step. -/
theorem inv_den_le {x : ℚ} (h : x ≠ 0) {n : ℕ} (hd : x.den ≤ 2 ^ n) : 1 / 2 ^ n ≤ |(x : ℝ)| := by
  have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have n₁ : (1 : ℝ) ≤ |(x.num : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.2 h)
  have d₁ : (x.den : ℝ) ≤ 2 ^ n := by exact_mod_cast hd
  rw [Rat.cast_def x, abs_div, abs_of_pos d₀]
  gcongr

set_option maxHeartbeats 1000000 in
/-- **sinh and cosh store the same result in every build**, for `|x| ≤ 700`, under exp's conditions on the output, here at
both of its ends for sinh. -/
theorem hyp_determinism (cosine : Bool) {o : Out} {x : ℚ} (hx : |(x : ℝ)| ≤ 700) {E KMax W : ℕ} (hE : 1 ≤ E) (hE' : E ≤ 32)
    (hd : x.den ≤ 2 ^ (64 * E)) (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    (hK : o.policy = .wrap → |hyp cosine x| < 2 ^ KMax)
    (hK₁ : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    (hK₂ : cosine = false → o.policy ≠ .wrap → o.index (-2 ^ KMax) ≤ (o.first : ℝ) - 1)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    (t : TierUse o x W) (size : HypSize) (ddSize : DdHypSize) {fast : Build → Option Stored}
    (hf : t.Answers (hypCall cosine x E KMax W quick) false (fun b => hypValue b size cosine (t.rd.double b x))
      (fun b => hypAttemptBound b size cosine x t.rd) (fun b => ddHypValue b cosine x t.ddRd)
      (fun b => ddHypAttemptBound b ddSize cosine x t.ddRd) fast) (b₁ b₂ : Build) :
    (hypCall cosine x E KMax W quick).result o fast b₁ = (hypCall cosine x E KMax W quick).result o fast b₂ := by
  -- past 277 the double-double tier decides nothing
  wlog near : t.dd = true → |(x : ℝ)| ≤ 278 generalizing t
  · push Not at near
    obtain ⟨hdd, far⟩ := near
    refine this { t with dd := false, hdd := by simp } (fun b s h => ?_) (by simp)
    rcases hf b s h with h | h | ⟨-, full, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨c, hrd, -⟩ := t.hdd hdd
      obtain ⟨r₁, r₂, r₃, -⟩ := ddRead_hi b hrd hx (by norm_num)
      obtain ⟨v₁, v₂⟩ := ddHyp_far b ddSize.exp full cosine r₁ (by linarith) (by linarith)
      have z := ddTry_far b c v₁ (bound := ddHypAttemptBound b ddSize cosine x t.ddRd full)
        (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) v₂)
      change (b.ddTry o false t.lo t.hi t.margin (b.ddHyp (b.ddExpK full) cosine (b.ddRead x t.ddRd)) _).bind _ = _ at h
      rw [z] at h
      cases h
  have kernel : t.dbl = true → ∀ b, KernelResult (hypValue b size cosine (t.rd.double b x)) (hypAttemptBound b size cosine x t.rd)
      (hyp cosine x) := fun hb b => hyp_kernel b size cosine hx (t.hdbl hb).2
  have hx₁ : |(x : ℝ)| ≤ 1024 := by linarith
  refine one_input_at t (by simp) kernel (fun hb b full => ddHyp_result b ddSize cosine (near hb) (t.hdd hb).2.1 full)
    (fun r h => ?_) (fun s h j hj => ?_) (fun hz => ?_) hf b₁ b₂
  · unfold hypCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀ h₁ <;> rw [Option.some.injEq] at h <;> simp [← h, h₀, h₁, hyp]
  · simp only [hypCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    rcases hypCore_spec cosine KMax (mem_precisions hW hV) hx₁ with ⟨ha, hb⟩ | ⟨ha, -, -⟩
    · have e : o.exactIndex (hypCore cosine KMax x V).value (hypCore cosine KMax x V).scale = j := by
        simpa [Out.settle, Out.decide, ha] using hj
      rw [← e, ha]
      have sign : (0 ≤ x.num) ↔ (0 : ℝ) ≤ x := by rw [Rat.num_nonneg]; exact_mod_cast Iff.rfl
      change o.store (o.exactIndex (if cosine = true ∨ 0 ≤ x.num then 1 else -1) (-(KMax + 2))) = o.correct (hyp cosine x)
      by_cases hs : cosine = true ∨ 0 ≤ x.num
      · have p : 0 ≤ hyp cosine x := by
          unfold hyp; split_ifs with hc
          · exact (cosh_pos _).le
          · exact sinh_nonneg_iff.2 (sign.1 (hs.resolve_left (by simpa using hc)))
        rw [abs_of_nonneg p] at hK hb
        rw [ite_eq_left hs]; exact standIn_store hK hK₁ hb
      · push Not at hs
        have hc : cosine = false := by simpa using hs.1
        have p : hyp cosine x ≤ 0 := by
          rw [hc]; change sinh _ ≤ 0
          exact sinh_nonpos_iff.2 (le_of_lt (not_le.1 fun h => absurd (sign.2 h) (not_le.2 hs.2)))
        rw [abs_of_nonpos p] at hK hb
        rw [ite_eq_right (by push Not; exact hs)]
        exact standIn_store_neg (fun h => by linarith [hK h]) (hK₂ hc) (by linarith)
    · refine o.settle_sound ?_ ha hj
      exact hq V
  · have h₀ : x ≠ 0 := fun h => by simp [hypCall, h] at hz
    obtain ⟨V, hV, hV'⟩ := exists_deep W ((if cosine then 2 else 3) * (64 * E))
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    have V₁ : W + 128 ≤ V := by split_ifs at hV' <;> omega
    rcases hypCore_spec cosine KMax (by omega : 16 ≤ V) hx₁ with ⟨ha, -⟩ | ⟨h₁, h₂, h₃⟩
    · left; rw [ha]; simp [Out.decide]
    have err : 2 * ((hypCore cosine KMax x V).error : ℝ) * 2 ^ (-(hypCore cosine KMax x V).scale) ≤ 400 * 2 ^ (-((V + 10 : ℕ) : ℤ)) := by
      rw [h₃]
      have : ((hypCore cosine KMax x V).error : ℝ) ≤ 200 := by exact_mod_cast h₂
      gcongr; linarith
    refine resolves_far t kernel h₁ (fun h => by rw [h] at h₂; norm_num at h₂) ?_ (fun _ => lt_of_le_of_lt err ?_)
    · have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
      calc _ ≤ 400 * (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
        _ = 400 * (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num)]; ring
        _ ≤ 400 * (2 : ℝ) ^ (-147 : ℤ) := by gcongr <;> [norm_num; omega]
        _ ≤ _ := by norm_num
    · cases cosine
      · have V₂ : 64 * E + 9 ≤ V + 10 := by simp only [Bool.false_eq_true, ite_false] at hV'; omega
        have s : 1 / 2 ^ (64 * E) ≤ |hyp false x| := by
          refine (inv_den_le h₀ hd).trans ?_
          change _ ≤ |sinh _|
          rw [abs_sinh]; exact self_le_sinh_iff.2 (abs_nonneg _)
        refine lt_of_lt_of_le ?_ s
        rw [zpow_neg, zpow_natCast, one_div]
        have : (512 : ℝ) * 2 ^ (64 * E) ≤ 2 ^ (V + 10) := by
          calc _ = (2 : ℝ) ^ (64 * E + 9) := by rw [pow_add]; norm_num; ring
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) V₂
        have P : (0 : ℝ) < 2 ^ (64 * E) := by positivity
        rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ P]
        linarith
      · refine lt_of_lt_of_le ?_ ((one_le_cosh (x : ℝ)).trans (le_abs_self _))
        calc _ ≤ 400 * (2 : ℝ) ^ (-154 : ℤ) := by gcongr <;> [norm_num; omega]
          _ < 1 := by norm_num

theorem tanh_far (x : ℝ) : min |x| 1 / 3 ≤ |tanh x| := by
  have a : |tanh x| = tanh |x| := by
    rcases abs_choice x with h | h
    · have : 0 ≤ x := abs_eq_self.1 h
      rw [h, tanh_eq_sinh_div_cosh, abs_of_nonneg (div_nonneg (sinh_nonneg_iff.2 this) (cosh_pos _).le)]
    · have : x ≤ 0 := abs_eq_neg_self.1 h
      rw [h, tanh_neg, abs_of_nonpos]
      rw [tanh_eq_sinh_div_cosh]; exact div_nonpos_of_nonpos_of_nonneg (sinh_nonpos_iff.2 this) (cosh_pos _).le
  rw [a]
  set y := |x|
  have y₀ : 0 ≤ y := abs_nonneg x
  rw [tanh_eq_exp, le_div_iff₀ (by positivity)]
  have g₀ := exp_pos (-(2 * y))
  have g : (1 + 2 * y) * exp (-(2 * y)) ≤ 1 := by
    have h := add_one_le_exp (2 * y)
    have e : exp (2 * y) * exp (-(2 * y)) = 1 := by rw [← exp_add]; simp
    calc _ ≤ exp (2 * y) * exp (-(2 * y)) := by gcongr; linarith
      _ = 1 := e
  rcases le_total y 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- **tanh stores the same result in every build**, for `|x| ≤ 300`. -/
theorem tanh_determinism {o : Out} {inRange : Bool} (hr : inRange = true → o.first ≤ o.index (-1) ∧ o.index 1 ≤ o.last)
    {x : ℚ} (hx : |(x : ℝ)| ≤ 300) {Mag E W : ℕ} (hE : 1 ≤ E) (hE' : E ≤ 32) (hd : x.den ≤ 2 ^ (64 * E)) (hW : 16 ≤ W)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    (t : TierUse o x W) (size : HypSize) (ddSize : DdHypSize) {fast : Build → Option Stored}
    (hf : t.Answers (tanhCall x Mag E W quick) inRange (fun b => b.tanhValue size.N (t.rd.double b x))
      (fun b => tanhAttemptBound b size x t.rd) (fun b => ddTanhValue b x t.ddRd)
      (fun b => ddTanhAttemptBound b ddSize x t.ddRd) fast) (b₁ b₂ : Build) :
    (tanhCall x Mag E W quick).result o fast b₁ = (tanhCall x Mag E W quick).result o fast b₂ := by
  have kernel : t.dbl = true → ∀ b, KernelResult (b.tanhValue size.N (t.rd.double b x)) (tanhAttemptBound b size x t.rd)
      (tanh x) := fun hb b => tanh_kernel b size hx (t.hdbl hb).2
  have hx₁ : |(x : ℝ)| ≤ 512 := by linarith
  have one : |tanh (x : ℝ)| ≤ 1 := (abs_tanh_lt_one _).le
  refine one_input_at t (fun hi => ?_) kernel (fun hb b full => ddTanh_result b ddSize hx (t.hdd hb).2.1 full)
    (fun r h => ?_) (fun s h j hj => ?_) (fun hz => ?_) hf b₁ b₂
  · exact ⟨(hr hi).1.trans (o.index_mono (abs_le.1 one).1), (o.index_mono (abs_le.1 one).2).trans (hr hi).2⟩
  · unfold tanhCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀
    rw [Option.some.injEq] at h; simp [← h, h₀]
  · simp only [tanhCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (tanhCore_spec (mem_precisions hW hV) hx₁).1 hj
    exact hq V
  · have h₀ : x ≠ 0 := fun h => by simp [tanhCall, h] at hz
    obtain ⟨V, hV, hV'⟩ := exists_deep W (max (deepScaled Mag 2886) (3 * (64 * E)))
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    have V₁ : W + 128 ≤ V := by omega
    have V₂ : 64 * E + 9 ≤ V + 10 := by omega
    obtain ⟨h₁, h₂, h₃⟩ := tanhCore_spec (by omega : 16 ≤ V) hx₁
    have err : 2 * ((tanhCore x V).error : ℝ) * 2 ^ (-(tanhCore x V).scale) = 8 * 2 ^ (-((V + 10 : ℕ) : ℤ)) := by
      rw [h₂, h₃]; norm_num
    refine resolves_far t kernel h₁ (by rw [h₂]; norm_num) ?_ (fun _ => ?_)
    · rw [err]
      calc _ ≤ 8 * (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
        _ = 8 * (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num)]; ring
        _ ≤ 8 * (2 : ℝ) ^ (-147 : ℤ) := by gcongr <;> [norm_num; omega]
        _ ≤ _ := by norm_num
    · rw [err]
      refine lt_of_lt_of_le ?_ (tanh_far (x : ℝ))
      have s : 1 / 2 ^ (64 * E) ≤ min |(x : ℝ)| 1 :=
        le_min (inv_den_le h₀ hd) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
      refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right s (by norm_num))
      rw [zpow_neg, zpow_natCast, div_div]
      have : (512 : ℝ) * 2 ^ (64 * E) ≤ 2 ^ (V + 10) := by
        calc _ = (2 : ℝ) ^ (64 * E + 9) := by rw [pow_add]; norm_num; ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) V₂
      have P : (0 : ℝ) < 2 ^ (64 * E) := by positivity
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith

end Libq
