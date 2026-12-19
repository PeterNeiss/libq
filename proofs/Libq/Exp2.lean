module

public import Libq.ExpLike
public import Libq.ExpCall

/-!
# exp2 stores the same result in every build

`exp_k::exp2` (include/q/math/detail/fp.hpp), `kernels::exp2` (dd.hpp) and `exp2_core` (cores.hpp), for |x| ≤ 1000.
The core is exact at the integers: its result there has no error.
-/

@[expose] public section

namespace Libq
open Real

theorem exp_log_two_mul (x : ℝ) : exp (log 2 * x) = 2 ^ x := by rw [rpow_def_of_pos (by norm_num)]

/-! ## The double tier -/

/-- `ln2_full`. -/
def ln2Full : ℚ := 0x162e42fefa39ef / 2 ^ 53

/-- `exp_k::exp2`. -/
def Machine.exp2Value {α : Type} [Field α] [LinearOrder α] (b : Machine α) (N : ℕ) (x : α) : α :=
  b.rnd (b.horner (fun k => (((expFit N).at k : ℚ) : α)) (b.rnd (b.rnd (x - b.nint x) * (ln2Full : α))) N 0 * 2 ^ b.nint x)

/-- `exp_k::Rel2`, before `up`. -/
def expRel2 (N : ℕ) : ℚ :=
  (hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 * (14144 / 10000) + dyadic (expFit N).err + (u + 5 / 4 / 2 ^ 55) * rExp

theorem expRel2_facts {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) : 3 / 2 * u ≤ expRel2 N ∧ expRel2 N ≤ 1 / 5500 := by
  interval_cases N <;> decide +kernel

theorem exp2Value_err (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {x : ℝ} (hx : IsDouble x) :
    |b.exp2Value N x - exp (log 2 * x)| ≤ 1.16 * (1.0001 * ((expRel2 N : ℚ) : ℝ)) * b.exp2Value N x + 4 * η
      ∧ 0 ≤ b.exp2Value N x ∧ exp (log 2 * x) ≤ 1.001 * b.exp2Value N x + 4 * η := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have near := b.nint_near x
  have e₁ : b.rnd (x - b.nint x) = x - b.nint x := b.rnd_eq (hx.sub_int near)
  set k := b.nint x
  have c : ((ln2Full : ℚ) : ℝ) = 6243314768165359 / 9007199254740992 := by norm_num [ln2Full]
  have l := log_two_near
  have hε : (2 : ℝ) ^ (-86 : ℤ) = 1 / 77371252455336267181195264 := by norm_num
  rw [hε] at l
  obtain ⟨l₁, l₂⟩ := abs_le.1 l
  norm_num [ln2Hi, ln2Lo] at l₁ l₂
  set f := x - k
  -- the product with ln 2 rounds once, on top of the constant's error
  have r := b.rnd_err (f * (ln2Full : ℚ))
  have fL : |f * ((ln2Full : ℚ) : ℝ)| ≤ 0.34657361 := by
    rw [abs_mul, c, abs_of_pos (by norm_num : (0 : ℝ) < 6243314768165359 / 9007199254740992)]
    calc _ ≤ (1 / 2 : ℝ) * (6243314768165359 / 9007199254740992) := by gcongr
      _ ≤ _ := by norm_num
  have fε : |f * (((ln2Full : ℚ) : ℝ) - log 2)| ≤ 1 / 2 * (1.25 * 0.6932 / 2 ^ 55) := by
    rw [abs_mul]
    have : |((ln2Full : ℚ) : ℝ) - log 2| ≤ 1.25 * 0.6932 / 2 ^ 55 := by rw [c, abs_le]; norm_num; constructor <;> linarith
    gcongr
  set ρ := b.rnd (f * (ln2Full : ℚ))
  have r₃ : |ρ - f * log 2| ≤ 0.3466 * (U + 1.25 / 2 ^ 55) := by
    calc _ = |(ρ - f * (ln2Full : ℚ)) + f * (((ln2Full : ℚ) : ℝ) - log 2)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; norm_num at *; linarith
  have rv : ((rExp : ℚ) : ℝ) = 0.3466796875 := by rw [rExp_val]; norm_num
  have r₁ : |ρ| ≤ rExp := by
    have := abs_sub_abs_le_abs_sub ρ (f * (ln2Full : ℚ))
    rw [rv]; rw [hU] at r hη'; linarith
  have rel : ((expRel2 N : ℚ) : ℝ) = expPolyRel N + 0.3466796875 * (U + 1.25 / 2 ^ 55) := by
    rw [expRel2, expPolyRel]; push_cast; rw [u_cast, rv]; ring
  have top : ((expRel2 N : ℚ) : ℝ) ≤ 1 / 5500 := by
    have := (Rat.cast_le (K := ℝ)).2 (expRel2_facts h₁ h₂).2; push_cast at this; exact this
  have shape : b.exp2Value N x = b.rnd (b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) ρ N 0 * 2 ^ k) := by
    unfold Machine.exp2Value; rw [e₁]
  have ex : exp (log 2 * x) = exp (f * log 2) * 2 ^ k := by rw [← exp_int_mul_log_two, ← exp_add]; congr 1; ring
  rw [shape]
  have δ₀ : 0 ≤ U + 1.25 / 2 ^ 55 := by have := U_pos; positivity
  have fin : expPolyRel N + 0.3466 * (U + 1.25 / 2 ^ 55) ≤ 0.0002 := by linarith
  obtain ⟨p₁, p₂, p₃⟩ := expPoly_err b h₁ h₂ r₁ r₃ (by rw [hU]; norm_num) fin ex
  refine ⟨p₁.trans ?_, p₂, p₃⟩
  have R : 0 ≤ ((expRel2 N : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 (expRel2_facts h₁ h₂).1
    push_cast at this; rw [u_cast] at this; linarith [U_pos]
  gcongr
  linarith

/-- The size of `exp_k` at the output's target, and its constant `Rel2`. -/
structure Exp2Size where
  N : ℕ
  Rel : ℝ
  h₁ : 4 ≤ N
  h₂ : N ≤ 13
  hRel : ((expRel2 N : ℚ) : ℝ) ≤ 1.001 * Rel

theorem reading_le (b : Build) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) {M : ℝ} (hx : |(x : ℝ)| ≤ M) :
    IsDouble (rd.double b x) ∧ |rd.double b x| ≤ 1.001 * M := by
  cases rd with
  | exact => exact ⟨hrd, by change |(x : ℝ)| ≤ _; linarith [abs_nonneg (x : ℝ)]⟩
  | index p q j =>
    obtain ⟨p₀, q₀, -, q₁, e⟩ := hrd
    have near := inputDouble_err b p₀ q₀ q₁ j
    have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
    rw [← e'] at near
    refine ⟨b.rnd_double _, ?_⟩
    change |b.inputDouble p q j| ≤ _
    have := abs_sub_abs_le_abs_sub (b.inputDouble p q j) (x : ℝ)
    norm_num at near; linarith [abs_nonneg (x : ℝ)]

noncomputable def exp2AttemptBound (b : Build) (size : Exp2Size) (x : ℚ) (rd : Reading) : ℝ :=
  let v := b.exp2Value size.N (rd.double b x)
  b.fpInputBound rd (b.expBound size.Rel v) (rd.double b x) |v|

theorem exp2_kernel (b : Build) (size : Exp2Size) {x : ℚ} (hx : |(x : ℝ)| ≤ 1000) {rd : Reading} (hrd : rd.Fits x) :
    KernelResult (b.exp2Value size.N (rd.double b x)) (exp2AttemptBound b size x rd) (exp (log 2 * x)) := by
  obtain ⟨d, r⟩ := reading_le b hrd hx
  obtain ⟨e₁, v₀, e₂⟩ := exp2Value_err b size.h₁ size.h₂ d
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have rU : 1.4 * U ≤ size.Rel := by
    have h := (Rat.cast_le (K := ℝ)).2 (expRel2_facts size.h₁ size.h₂).1
    push_cast at h; rw [u_cast] at h
    have := size.hRel; have := U_pos; linarith
  have R₀ : 0 ≤ ((expRel2 size.N : ℚ) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 (expRel2_facts size.h₁ size.h₂).1
    push_cast at h; rw [u_cast] at h; linarith [U_pos]
  refine expLike_fp b hrd (by linarith) (by linarith) (b.rnd_double _) v₀ (by linarith) rU ?_ e₂
  refine e₁.trans (add_le_add_left ?_ _)
  rw [← mul_assoc (1.162 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith [size.hRel]) v₀

/-! ## The double-double tier -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `exp2` over a set: e^y with y = x·ln 2. -/
def ddExp2 (full : Bool) (x : DD α) : DD α := if full then b.fullExp (b.ddMul x b.ddLn2) else b.leanExp (b.ddMul x b.ddLn2)

/-- `exp2_rel(x)·v + tiny`: `L` is the double 0.6932, and `C` what the product with ln 2 adds for each unit of |y|. -/
def ddExp2Bound (Rel Red L C x v : α) : α :=
  let y := b.rnd (L * |x|)
  let r := if Red = 0 then Rel else b.rnd (Rel + b.prod 31 Red (max 1 y))
  b.rnd (b.prod 36 (b.rnd (r + b.prod 35 C y)) v + 1 / 2 ^ 500)

end Machine

/-- `exp_rel`'s rounded value, from below. -/
theorem relPart_ge (b : Build) {Rel Red M : ℝ} (h₁ : 0 ≤ Rel) (h₂ : 0 ≤ Red) (hM : 0 ≤ M) :
    0.9999 * (Rel + Red * M) - 3 * η ≤ (if Red = 0 then Rel else b.rnd (Rel + b.prod 31 Red M))
      ∧ 0 ≤ (if Red = 0 then Rel else b.rnd (Rel + b.prod 31 Red M)) := by
  have hη := η_pos
  split_ifs with h
  · rw [h, zero_mul, add_zero]; exact ⟨by linarith, h₁⟩
  · have a₁ := prod_ge b 31 h₂ hM
    have RM : 0 ≤ Red * M := by positivity
    have p₁ : 0 ≤ b.prod 31 Red M := by
      unfold Machine.prod; split_ifs
      · exact RM
      · exact b.rnd_nonneg RM
    have a₂ := rnd_ge b (by linarith : 0 ≤ Rel + b.prod 31 Red M)
    refine ⟨?_, b.rnd_nonneg (by linarith)⟩
    rw [U_val] at *; linarith

/-- The kernels' constants, those of exp's and the product's. -/
structure DdExp2Size where
  exp : DdExpSize
  L : ℝ
  C : ℝ
  hL : 0.69319 ≤ L ∧ L ≤ 0.69321
  hC : 11 / 2 ^ 106 ≤ C ∧ C ≤ 1 / 2 ^ 100

noncomputable def ddExp2Value (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ := b.ddExp2 full (b.ddRead x rd)
noncomputable def ddExp2AttemptBound (b : Build) (size : DdExp2Size) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead x rd
  let v := ddExp2Value b x rd full
  b.ddInputBound rd (b.ddExp2Bound (size.exp.Rel full) (size.exp.Red full) size.L size.C X.hi v.hi) X.hi |v.hi|

/-- Both exp kernels at once, with their bound's two constants. -/
theorem ddExpKernel_err (b : Build) (size : DdExpSize) (full : Bool) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 701) :
    let v := if full then b.fullExp x else b.leanExp x
    let K := size.Rel full + size.Red full * max 1 |x.hi|
    v.Ok ∧ 2 ^ (-1015 : ℤ) ≤ v.hi ∧ |v.val - exp x.val| ≤ 1.0101 * K * v.hi + η ∧ 19.4 / 2 ^ 106 ≤ K ∧ 0 ≤ size.Red full
      ∧ 0 ≤ size.Rel full ∧ v.Tight := by
  intro v K
  have hU := U_val
  obtain ⟨s₁, s₂, s₃, s₄⟩ := (⟨size.hLean, size.hFull, size.hRed, size.hZero⟩ : _ ∧ _ ∧ _ ∧ _)
  have M₁ := le_max_left 1 |x.hi|
  have M₂ : max 1 |x.hi| ≤ 701 := max_le (by norm_num) hx'
  have M₀ : 0 ≤ max 1 |x.hi| := by linarith
  cases full
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := leanExp_err b hx hx'
    have Ke : K = size.Rel false := by change size.Rel false + size.Red false * _ = _; rw [s₄, zero_mul, add_zero]
    rw [hU] at s₁
    refine ⟨k₁, k₂, k₃.trans ?_, ?_, by rw [s₄], by norm_num at s₁; linarith, k₄⟩
    · have v₀ : 0 ≤ (b.leanExp x).hi := le_trans (by positivity) k₂
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ v₀) le_rfl
      have : 3.03 / 2 ^ 106 * max 1 |x.hi| ≤ 3.03 / 2 ^ 106 * 701 := by gcongr
      rw [Ke, hU]; norm_num at *; linarith
    · rw [Ke]; norm_num at s₁ ⊢; linarith
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := fullExp_err b hx hx'
    have r : 3 / 2 ^ 106 * max 1 |x.hi| ≤ size.Red true * max 1 |x.hi| := by gcongr
    have r₀ : (0 : ℝ) ≤ 3 / 2 ^ 106 * max 1 |x.hi| := by positivity
    have Ke : K = size.Rel true + size.Red true * max 1 |x.hi| := rfl
    refine ⟨k₁, k₂, k₃.trans ?_,
      by rw [Ke]; linarith only [s₂, r, r₀, (by norm_num : (19.4 : ℝ) / 2 ^ 106 ≤ 19.41 / 2 ^ 106)], le_trans (by positivity) s₃, le_trans (by positivity) s₂, k₄⟩
    have v₀ : 0 ≤ (b.fullExp x).hi := le_trans (by positivity) k₂
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ v₀) le_rfl
    rw [Ke]; linarith

theorem ddExp2_result (b : Build) (size : DdExp2Size) {x : ℚ} (hx : |(x : ℝ)| ≤ 1000) {rd : DdReading} (hrd : rd.Fits x)
    (full : Bool) : DdResult (ddExp2Value b x rd full) (ddExp2AttemptBound b size x rd full) (exp (log 2 * x)) := by
  obtain ⟨r₁, -, r₃⟩ := ddRead_near b hrd
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have la : |log 2| = log 2 := abs_of_pos (by linarith)
  set X := b.ddRead (x : ℝ) rd with hX
  have X₁ : |X.hi| ≤ 1001 := by
    have h₁ := r₁.hi_le
    have h₂ := abs_sub_abs_le_abs_sub X.val (x : ℝ)
    have h₃ : 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ 37.5 / 2 ^ 106 * 1000 := by gcongr
    rw [hU] at h₁; norm_num at h₂ h₃ hx ⊢; linarith
  have X₂ := abs_nonneg X.hi
  -- the product with ln 2
  have Ln := ddLn2_near b
  obtain ⟨m₁, m₂⟩ := b.ddMul_err r₁ Ln.ok
  have Lh : |b.ddLn2.hi| ≤ 0.69315 := (Ln.hi_le (V := 0.693148) (by rw [la]; linarith)).trans (by norm_num)
  have m₃ : |X.hi| * |b.ddLn2.hi| ≤ |X.hi| * 0.69315 := by gcongr
  have Xv : |X.val| ≤ 1.000001 * |X.hi| := by have := r₁.val_le; rw [hU] at this; linarith
  have m₄ := abs_mul_le Xv Ln.err
  set y := b.ddMul X b.ddLn2
  have m₅ : |y.val - log 2 * X.val| ≤ 7.1 / 2 ^ 106 * |X.hi| + 8 * η := by
    rw [UU_val] at m₂
    calc _ = |(y.val - X.val * b.ddLn2.val) + X.val * (b.ddLn2.val - log 2)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have ηs : 8 * η ≤ 1e-20 := by norm_num at hη' ⊢; linarith
  have m₆ : |log 2 * X.val| ≤ 0.69314819 * |X.hi| := by
    rw [abs_mul, la]
    calc _ ≤ 0.6931472 * (1.000001 * |X.hi|) := by gcongr; linarith
      _ ≤ _ := by linarith
  have m₇ : 7.1 / 2 ^ 106 * |X.hi| ≤ 1e-25 := by
    calc _ ≤ 7.1 / 2 ^ 106 * (1001 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have y₁ : |y.hi| ≤ 0.693149 * |X.hi| + 1e-19 := by
    have h₁ := m₁.hi_le
    have h₂ := abs_sub_abs_le_abs_sub y.val (log 2 * X.val)
    rw [hU] at h₁; linarith
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, -⟩ := ddExpKernel_err b size.exp full m₁ (by linarith)
  have shape : ddExp2Value b x rd full = if full then b.fullExp y else b.leanExp y := rfl
  unfold ddExp2AttemptBound
  rw [shape]
  dsimp only
  rw [← hX]
  set v := if full then b.fullExp y else b.leanExp y
  have vp : 0 < v.hi := lt_of_lt_of_le (by positivity) k₂
  set K := size.exp.Rel full + size.exp.Red full * max 1 |y.hi| with hK
  obtain ⟨h₁, h₂⟩ := size.hL
  obtain ⟨h₃, h₄⟩ := size.hC
  -- the bound's y
  have LX : 0 ≤ size.L * |X.hi| := by positivity
  have y₂ := rnd_ge b LX
  have y₃ : |y.hi| ≤ 1.0000001 * b.rnd (size.L * |X.hi|) + 2e-19 := by
    have : 0.69319 * |X.hi| ≤ size.L * |X.hi| := by gcongr
    rw [hU] at y₂; linarith
  have y₀ := b.rnd_nonneg LX
  have y₄ : b.rnd (size.L * |X.hi|) ≤ 701 := by
    have e := (abs_le.1 (b.rnd_err (size.L * |X.hi|))).2
    have : size.L * |X.hi| ≤ 0.69321 * 1001 := by gcongr
    rw [abs_of_nonneg LX, hU] at e; linarith
  set Y := b.rnd (size.L * |X.hi|)
  set M := max 1 Y with hM
  have M₁ := le_max_left 1 Y
  have M₂ := le_max_right 1 Y
  have M₃ : M ≤ 701 := max_le (by norm_num) y₄
  have KM : max 1 |y.hi| ≤ 1.0000002 * M := max_le (by linarith) (by linarith)
  have C₀ : 0 ≤ size.C := le_trans (by positivity) h₃
  have CY : 0 ≤ size.C * Y := by positivity
  set K' := size.exp.Rel full + size.exp.Red full * M + size.C * Y with hK'
  have RM : 0 ≤ size.exp.Red full * M := mul_nonneg k₅ (by linarith)
  have K₁ : K ≤ 1.0000002 * (size.exp.Rel full + size.exp.Red full * M) := by
    have : size.exp.Red full * max 1 |y.hi| ≤ size.exp.Red full * (1.0000002 * M) := by gcongr
    rw [hK]; linarith
  have K₂ : 19 / 2 ^ 106 ≤ K' := by rw [hK']; norm_num at k₄ ⊢; linarith
  have K₃ : K' ≤ 1e-3 := by
    obtain ⟨t₁, t₂⟩ := size.exp.top full
    have : size.exp.Red full * M ≤ 1 / 10 ^ 9 * 701 := mul_le_mul t₂ M₃ (by linarith) (by norm_num)
    have : size.C * Y ≤ 1 / 2 ^ 100 * 701 := mul_le_mul h₄ y₄ y₀ (by positivity)
    rw [hK']; norm_num at *; linarith
  refine expLike_dd b hrd (K := K') (by linarith) (by linarith) (by linarith) k₁ k₂ K₂ K₃ ?_ ?_
  · -- the kernel at y, and y against x·ln 2
    set d := 7.1 / 2 ^ 106 * |X.hi| + 8 * η with hd
    have d₀ : 0 ≤ d := by positivity
    have move : |exp y.val - exp (log 2 * X.val)| ≤ exp y.val * (1.001 * d) := by
      have := exp_mul_move (c := 1) (x := log 2 * X.val) (x' := y.val) zero_le_one le_rfl m₅ (by rw [hd]; norm_num at m₇ ⊢; linarith)
      simpa using this
    have ηv : η ≤ 1e-9 * v.hi := by
      have e : η * 2 ^ 60 = 2 ^ (-1015 : ℤ) := by
        unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [← e] at k₂
      norm_num at k₂; linarith
    have val : |v.val| ≤ 1.001 * v.hi := by have := k₁.val_le; rw [abs_of_pos vp, hU] at this; linarith
    have eX : exp y.val ≤ 1.0031 * v.hi := by
      have h₁ := (abs_le.1 k₃).1
      have : K ≤ 1.0000002 * 1e-3 := by linarith
      have h₂ : K * v.hi ≤ 1.0000002 * 1e-3 * v.hi := by gcongr
      linarith [le_abs_self v.val]
    -- d against C·Y
    have dC : 1.0041031 * d ≤ 1.0101 * (size.C * Y) + 9 * η := by
      have a₁ : 0.69319 * |X.hi| ≤ size.L * |X.hi| := by gcongr
      have a₂ : 0.693189 * |X.hi| - η ≤ Y := by rw [hU] at y₂; linarith
      have a₃ : 11 / 2 ^ 106 * Y ≤ size.C * Y := by gcongr
      have a₄ : 11 / 2 ^ 106 * η ≤ 1e-9 * η := by gcongr; norm_num
      have a₅ : 11 / 2 ^ 106 * (0.693189 * |X.hi| - η) ≤ 11 / 2 ^ 106 * Y := by gcongr
      rw [hd]; linarith
    have big : 9 * η * v.hi ≤ 1e-6 * (19 / 2 ^ 106) * v.hi := mul_le_mul_of_nonneg_right
      (by linarith only [hη', hη, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1e-6 * (19 / 2 ^ 106))]) vp.le
    calc |v.val - exp (log 2 * X.val)| = |(v.val - exp y.val) + (exp y.val - exp (log 2 * X.val))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (1.0101 * K * v.hi + η) + (1.0031 * v.hi) * (1.001 * d) := add_le_add k₃ (move.trans (by gcongr))
      _ = 1.0101 * K * v.hi + η + 1.0041031 * d * v.hi := by ring
      _ ≤ 1.0101 * K * v.hi + η + (1.0101 * (size.C * Y) + 9 * η) * v.hi := by gcongr
      _ = (1.0101 * K + 1.0101 * (size.C * Y)) * v.hi + 9 * η * v.hi + η := by ring
      _ ≤ (1.0101 * K + 1.0101 * (size.C * Y)) * v.hi + 1e-6 * (19 / 2 ^ 106) * v.hi + η := by linarith
      _ = (1.0101 * K + 1.0101 * (size.C * Y) + 1e-6 * (19 / 2 ^ 106)) * v.hi + η := by ring
      _ ≤ _ := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ vp.le) le_rfl
        rw [hK'] at K₂ ⊢; linarith
  · unfold Machine.ddExp2Bound
    dsimp only
    have rel : 0.9999 * (size.exp.Rel full + size.exp.Red full * M) - 3 * η
          ≤ (if size.exp.Red full = 0 then size.exp.Rel full else b.rnd (size.exp.Rel full + b.prod 31 (size.exp.Red full) M))
        ∧ 0 ≤ (if size.exp.Red full = 0 then size.exp.Rel full
          else b.rnd (size.exp.Rel full + b.prod 31 (size.exp.Red full) M)) := relPart_ge b k₆ k₅ (by linarith)
    obtain ⟨e₁, e₂⟩ := rel
    set R := if size.exp.Red full = 0 then size.exp.Rel full else b.rnd (size.exp.Rel full + b.prod 31 (size.exp.Red full) M)
    have a₁ := prod_ge b 35 C₀ y₀
    have big : 1000 * η ≤ 1e-6 * K' := by norm_num at hη' K₂ ⊢; linarith
    have s₀ : 0 ≤ R + b.prod 35 size.C Y := by rw [hU] at a₁; linarith
    have a₂ := rnd_ge b s₀
    have a₃ : 0.9998 * K' - 6 * η ≤ b.rnd (R + b.prod 35 size.C Y) := by rw [hK']; rw [hU] at a₁ a₂; linarith
    have a₄ := relTiny_ge b 36 (b.rnd_nonneg s₀) vp.le
    have a₅ : (0.9998 * K' - 6 * η) * v.hi ≤ b.rnd (R + b.prod 35 size.C Y) * v.hi := by gcongr
    have a₆ : 6 * η * v.hi ≤ 1e-6 * K' * v.hi := mul_le_mul_of_nonneg_right (by linarith only [big, hη]) vp.le
    have Kv : 0 ≤ K' * v.hi := mul_nonneg (le_trans (by positivity) K₂) vp.le
    linarith

/-! ## The integer path -/

/-- `exp2_core::run<W>`: 2^k·e^(f·ln 2) with f = x − k in [0, 1), or where f·ln 2 is past half of it f − 1. -/
def exp2Core (KMax : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  let S := W + 8 + KMax
  let k := ⌊x⌋
  if (KMax : ℤ) < k then ⟨1, -(KMax + 2), 0⟩
  else if k < -(S + 2) then ⟨1, S + 2, 1⟩
  else if x - k = 0 then ⟨1, -k, 0⟩
  else
    let L := ln2Q S
    let r := truncDiv (toScale (x - k) S * L) (2 ^ S)
    if L / 2 < r then ⟨expSeriesQ (r - L) S (expTerms S) 0, S - (k + 1), 14⟩
    else ⟨expSeriesQ r S (expTerms S) 0, S - k, 14⟩

theorem exp2Core_spec (KMax : ℕ) {W : ℕ} (hW : 16 ≤ W) (x : ℚ) :
    ((exp2Core KMax x W) = ⟨1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ exp (log 2 * x))
      ∨ ((exp2Core KMax x W).Holds (exp (log 2 * x)) ∧ (exp2Core KMax x W).error ≤ 14 ∧ exp (log 2 * x) ≤ 2 ^ (KMax + 1)
        ∧ (|(x : ℝ)| ≤ W + 8 → 2 ^ (-(exp2Core KMax x W).scale) * (exp2Core KMax x W).error
          ≤ 21 * 2 ^ (-((W + 8 + KMax : ℕ) : ℤ)) * exp (log 2 * x))) := by
  unfold exp2Core
  dsimp only
  set S := W + 8 + KMax with hS
  set k := ⌊x⌋ with hk
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have f₁ : ((k : ℤ) : ℝ) ≤ x := by exact_mod_cast Int.floor_le x
  have f₂ : (x : ℝ) < k + 1 := by exact_mod_cast Int.lt_floor_add_one x
  have low : |(x : ℝ)| ≤ W + 8 → ¬ k < -((S : ℤ) + 2) := by
    intro hx h
    have : (k : ℝ) + 1 ≤ -((S : ℝ) + 2) := by exact_mod_cast h
    have : (S : ℝ) = W + 8 + KMax := by rw [hS]; push_cast; ring
    have : (0 : ℝ) ≤ KMax := by positivity
    linarith [(abs_le.1 hx).1]
  have s₁ : (16777216 : ℝ) ≤ 2 ^ S := by
    calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  -- a power of 2 times e^ρ
  have value : ∀ (n : ℤ) (ρ : ℝ), log 2 * x = ρ + n * log 2 → exp (log 2 * x) = exp ρ * 2 ^ n := fun n ρ h => by
    rw [h, exp_add, exp_int_mul_log_two]
  have wide : ∀ {n : ℤ} {ρ : ℝ}, log 2 * x = ρ + n * log 2 → 0.69 ≤ exp ρ → ∀ e : ℝ, 0 ≤ e → e ≤ 14 →
      2 ^ (-((S : ℤ) - n)) * e ≤ 21 * 2 ^ (-((S : ℕ) : ℤ)) * exp (log 2 * x) := fun {n ρ} h g e e₀ e₁ => by
    rw [value n ρ h, neg_sub, sub_eq_add_neg, zpow_add₀ (by norm_num)]
    have p₁ : (0 : ℝ) < 2 ^ n := by positivity
    have p₂ : (0 : ℝ) < 2 ^ (-(S : ℤ)) := by positivity
    calc (2 : ℝ) ^ n * 2 ^ (-(S : ℤ)) * e ≤ 2 ^ n * 2 ^ (-(S : ℤ)) * (21 * exp ρ) := by gcongr; linarith
      _ = _ := by ring
  split_ifs with h₁ h₂ h₃ h₄
  · left
    refine ⟨rfl, ?_⟩
    have : (KMax : ℝ) + 1 ≤ k := by exact_mod_cast h₁
    calc (2 : ℝ) ^ KMax = exp (((KMax : ℤ) : ℝ) * log 2) := by rw [exp_int_mul_log_two, zpow_natCast]
      _ ≤ _ := exp_le_exp.2 (by push_cast; rw [mul_comm]; gcongr; linarith)
  · -- far below the scale: an interval from 0
    right
    have xS : log 2 * x ≤ ((-(S + 2 : ℤ) : ℤ) : ℝ) * log 2 := by
      have : (k : ℝ) + 1 ≤ ((-(S + 2 : ℤ) : ℤ) : ℝ) := by exact_mod_cast h₂
      rw [mul_comm]; gcongr; linarith
    have up : exp (log 2 * x) ≤ 2 ^ (-(S + 2 : ℤ)) := by rw [← exp_int_mul_log_two]; exact exp_le_exp.2 xS
    refine ⟨?_, by norm_num, ?_, fun h => absurd h₂ (low h)⟩
    · unfold Approx.Holds
      dsimp only
      have z : (2 : ℝ) ^ (-(S + 2 : ℤ)) * 2 ^ (S + 2 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
      have p : (0 : ℝ) < 2 ^ (S + 2 : ℤ) := by positivity
      have up' : exp (log 2 * x) * 2 ^ (S + 2 : ℤ) ≤ 1 := by rw [← z]; gcongr
      have lo : 0 < exp (log 2 * x) * 2 ^ (S + 2 : ℤ) := mul_pos (exp_pos _) p
      push_cast; rw [abs_le]; constructor <;> linarith
    · refine up.trans ((zpow_le_one_of_nonpos₀ (by norm_num) (by omega)).trans (one_le_pow₀ (by norm_num)))
  · -- an integer: exact
    right
    have h₁' : k ≤ KMax := not_lt.1 h₁
    have xk : (x : ℝ) = k := by have := sub_eq_zero.1 h₃; exact_mod_cast this
    have v := value k 0 (by rw [xk]; ring)
    rw [exp_zero, one_mul] at v
    refine ⟨?_, by norm_num, ?_, fun _ => by simp only [Nat.cast_zero, mul_zero]; positivity⟩
    · unfold Approx.Holds; dsimp only
      rw [v, ← zpow_add₀ (by norm_num)]; simp
    · rw [v, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  all_goals
    right
    have h₁' : k ≤ KMax := not_lt.1 h₁
    have e₁ := toScale_err (x - k) (S : ℤ)
    have e₂ := ln2Q_err (W := S) (by omega)
    have e₃ := truncDiv_err (toScale (x - k) S * ln2Q S) (d := 2 ^ S) (by positivity)
    set L := ln2Q S
    set t := toScale (x - k) S
    set r := truncDiv (t * L) (2 ^ S) with hr
    push_cast at e₁ e₃
    rw [zpow_natCast] at e₁
    set D : ℝ := 2 ^ S with hD
    have D₀ : 0 < D := by linarith
    have f₀ : 0 ≤ (x : ℝ) - k := by linarith
    -- r against f·ln 2
    have e₄ : |(r : ℝ) - (x - k) * log 2 * D| ≤ 2.4 := by
      have e : (r : ℝ) - (x - k) * log 2 * D = (r - t * L / D) + ((t - (x - k) * D) * L + (x - k) * D * (L - log 2 * D)) / D := by
        field_simp; ring
      have La : |(L : ℝ)| ≤ 0.69315 * D := by
        have := abs_sub_abs_le_abs_sub (L : ℝ) (log 2 * D)
        rw [abs_of_pos (by positivity : 0 < log 2 * D)] at this
        have : log 2 * D ≤ 0.6931472 * D := by gcongr; linarith
        linarith
      have q : |((t - (x - k) * D) * L + (x - k) * D * (L - log 2 * D)) / D| ≤ 1.36 := by
        rw [abs_div, abs_of_pos D₀, div_le_iff₀ D₀]
        have m₁ := abs_mul_le e₁ La
        have m₂ : |(x - k) * D * ((L : ℝ) - log 2 * D)| ≤ 1 * D * 1 := by
          refine abs_mul_le ?_ e₂
          rw [abs_mul, abs_of_nonneg f₀, abs_of_pos D₀]; gcongr; linarith
        refine (abs_add_le _ _).trans ?_
        linarith
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
    obtain ⟨e₅, e₆⟩ := abs_le.1 e₄
    obtain ⟨e₇, e₈⟩ := abs_le.1 e₂
    have half : ((L / 2 : ℤ) : ℝ) ≤ L / 2 ∧ (L : ℝ) / 2 - 1 / 2 ≤ ((L / 2 : ℤ) : ℝ) := by
      have a₁ : 2 * (L / 2) ≤ L := by omega
      have a₂ : L ≤ 2 * (L / 2) + 1 := by omega
      have a₁' : (2 : ℝ) * ((L / 2 : ℤ) : ℝ) ≤ L := by exact_mod_cast a₁
      have a₂' : (L : ℝ) ≤ 2 * ((L / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast a₂
      constructor <;> linarith
    have fD : 0 ≤ (x - k) * log 2 * D := by positivity
  · -- the upper half: one power of 2 more
    have h₄' : ((L / 2 : ℤ) : ℝ) + 1 ≤ r := by exact_mod_cast h₄
    have id : log 2 * x = ((x - k) * log 2 - log 2) + ((k + 1 : ℤ) : ℝ) * log 2 := by push_cast; ring
    have ρ₁ : |(x - k) * log 2 - log 2| ≤ 0.35 := by
      have up : ((x : ℝ) - k) * log 2 ≤ 1 * log 2 := by gcongr; linarith
      have dn : 0.5 * log 2 - 0.001 ≤ (x - k) * log 2 := by
        by_contra hc
        push Not at hc
        have : (x - k) * log 2 * D ≤ (0.5 * log 2 - 0.001) * D := by gcongr
        linarith
      rw [abs_le]; constructor <;> linarith
    have arg : |((r - L : ℤ) : ℝ) - ((x - k) * log 2 - log 2) * D| ≤ 3.4 := by
      push_cast
      have e : (r : ℝ) - L - ((x - k) * log 2 - log 2) * D = (r - (x - k) * log 2 * D) - (L - log 2 * D) := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    obtain ⟨g₁, g₂, g₃⟩ := expSeries_run ρ₁ arg (by linarith)
    refine ⟨?_, le_rfl, ?_, ?_⟩
    · unfold Approx.Holds; dsimp only
      rw [value _ _ id]
      have : exp ((x - k) * log 2 - log 2) * 2 ^ (k + 1) * 2 ^ ((S : ℤ) - (k + 1)) = exp ((x - k) * log 2 - log 2) * D := by
        rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 1; rw [hD, ← zpow_natCast]; congr 1; ring
      rw [this, abs_sub_comm]; exact g₁.trans (by norm_num)
    · rw [value _ _ id]
      have up : exp ((x - k) * log 2 - log 2) ≤ 1 := by
        rw [exp_le_one_iff]
        have : ((x : ℝ) - k) * log 2 ≤ 1 * log 2 := by gcongr; linarith
        linarith
      calc _ ≤ 1 * (2 : ℝ) ^ ((KMax : ℤ) + 1) := by
            gcongr
            · norm_num
        _ = _ := by rw [one_mul]; exact_mod_cast rfl
    · exact fun _ => wide id g₂ _ (by norm_num) (by norm_num)
  · have h₄' : (r : ℝ) ≤ ((L / 2 : ℤ) : ℝ) := by exact_mod_cast not_lt.1 h₄
    have id : log 2 * x = (x - k) * log 2 + (k : ℝ) * log 2 := by ring
    have ρ₁ : |(x - k) * log 2| ≤ 0.35 := by
      rw [abs_of_nonneg (by positivity)]
      by_contra hc
      push Not at hc
      have : 0.35 * D ≤ (x - k) * log 2 * D := by gcongr
      have : log 2 * D ≤ 0.6931472 * D := by gcongr; linarith
      linarith
    obtain ⟨g₁, g₂, g₃⟩ := expSeries_run ρ₁ e₄ (by linarith)
    refine ⟨?_, le_rfl, ?_, ?_⟩
    · unfold Approx.Holds; dsimp only
      rw [value _ _ id]
      have : exp ((x - k) * log 2) * 2 ^ k * 2 ^ ((S : ℤ) - k) = exp ((x - k) * log 2) * D := by
        rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 1; rw [hD, ← zpow_natCast]; congr 1; ring
      rw [this, abs_sub_comm]; exact g₁.trans (by norm_num)
    · rw [value _ _ id]
      calc _ ≤ 2 * (2 : ℝ) ^ (KMax : ℤ) := by
            gcongr
            · linarith
            · norm_num
        _ = _ := by rw [zpow_natCast, pow_succ]; ring
    · exact fun _ => wide id g₂ _ (by norm_num) (by norm_num)

/-! ## Determinism -/

/-- The call. exp2 is exact at the integers through its core, so it has no exact case of its own. -/
noncomputable def exp2Call (x : ℚ) (Mag E KMax W : ℕ) (quick : ℕ → Quick) : Call where
  y := exp (log 2 * x)
  exact := none
  steps := steps (exp2Core KMax x) quick (precisions W (max (deepScaled Mag 1000) (2 * (64 * E))))

/-- **exp2 stores the same result in every build**, for `|x| ≤ 1000`, under exp's conditions on the output. -/
theorem exp2_determinism {o : Out} {x : ℚ} (hx : |(x : ℝ)| ≤ 1000) {Mag E KMax W : ℕ} (hx' : |(x : ℝ)| ≤ 2 ^ Mag)
    (hE : 1 ≤ E) (hW : 16 ≤ W) (hK : o.policy = .wrap → exp (log 2 * x) < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    (t : TierUse o x W) (size : Exp2Size) (ddSize : DdExp2Size) {fast : Build → Option Stored}
    (hf : t.Answers (exp2Call x Mag E KMax W quick) false (fun b => b.exp2Value size.N (t.rd.double b x))
      (fun b => exp2AttemptBound b size x t.rd) (fun b => ddExp2Value b x t.ddRd) (fun b => ddExp2AttemptBound b ddSize x t.ddRd) fast)
    (b₁ b₂ : Build) :
    (exp2Call x Mag E KMax W quick).result o fast b₁ = (exp2Call x Mag E KMax W quick).result o fast b₂ := by
  have kernel : t.dbl = true → ∀ b, KernelResult (b.exp2Value size.N (t.rd.double b x)) (exp2AttemptBound b size x t.rd)
      (exp (log 2 * x)) := fun hb b => exp2_kernel b size hx (t.hdbl hb).2
  refine one_input_at t (by simp) kernel (fun hb b full => ddExp2_result b ddSize hx (t.hdd hb).2.1 full)
    (fun r h => by simp [exp2Call] at h) (fun s h j hj => ?_) (fun _ => ?_) hf b₁ b₂
  · simp only [exp2Call, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    rcases exp2Core_spec KMax (mem_precisions hW hV) x with ⟨ha, hb⟩ | ⟨ha, -⟩
    · have : o.exactIndex (exp2Core KMax x V).value (exp2Core KMax x V).scale = j := by
        simpa [Out.settle, Out.decide, ha] using hj
      rw [← this, ha]; exact standIn_store hK hK' hb
    · refine o.settle_sound ?_ ha hj
      exact hq V
  · obtain ⟨V, hV, hV'⟩ := exists_deep W (max (deepScaled Mag 1000) (2 * (64 * E)))
    have V₁ : W + 128 ≤ V := by omega
    have V₂ : |(x : ℝ)| ≤ V + 8 := by
      have : 2048 ≤ V ∨ 2 ^ Mag ≤ V := by unfold deepScaled at hV'; split_ifs at hV' <;> omega
      rcases this with h | h
      · have : (2048 : ℝ) ≤ V := by exact_mod_cast h
        linarith
      · have : (2 : ℝ) ^ Mag ≤ V := by exact_mod_cast h
        linarith
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, ?_⟩
    rcases exp2Core_spec KMax (by omega : 16 ≤ V) x with ⟨ha, -⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · left; rw [ha]; simp [Out.decide]
    refine resolves_rel t kernel (exp_pos _) h₃ h₁ (fun h => by rw [h] at h₂; norm_num at h₂) ?_
    have y₀ := exp_pos (log 2 * x)
    have p : 42 * (2 : ℝ) ^ (-((V + 8 + KMax : ℕ) : ℤ)) ≤ 2 ^ (-((KMax + W + 60 : ℕ) : ℤ)) := by
      calc _ ≤ (2 : ℝ) ^ (6 : ℤ) * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) := by gcongr; norm_num
        _ = 2 ^ (6 + -((V + 8 + KMax : ℕ) : ℤ)) := by rw [zpow_add₀ (by norm_num)]
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    calc _ = 2 * (2 ^ (-(exp2Core KMax x V).scale) * ((exp2Core KMax x V).error : ℝ)) := by ring
      _ ≤ 2 * (21 * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp (log 2 * x)) := mul_le_mul_of_nonneg_left (h₄ V₂) (by norm_num)
      _ = 42 * 2 ^ (-((V + 8 + KMax : ℕ) : ℤ)) * exp (log 2 * x) := by ring
      _ ≤ _ := by gcongr

end Libq
