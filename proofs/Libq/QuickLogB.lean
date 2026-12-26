module

public import Libq.LogB
public import Libq.QuickLog

/-!
# The quick kernels of log2 and log10, and their calls

`quick_logb_value` (include/q/math/detail/dd.hpp): the parts of `quick_log_value` times 1/ln B. The product of the high part
is error-free, and the last product stays with the decision, so only the rest rounds.
-/

@[expose] public section

namespace Libq
open Real

/-- `quick_logb_value`, from log's parts. -/
def Machine.quickLogBOf {α : Type} [Field α] [LinearOrder α] (b : Machine α) (c : DD α) (v : QuickParts α) : QuickParts α :=
  let p := b.twoProd v.p c.hi
  ⟨p.hi, b.rnd (v.a * c.hi), v.e, b.rnd (v.r * c.hi + b.rnd (v.p * c.lo + p.lo))⟩
def Machine.quickLogBParts {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α) (ten : Bool) (x : α) :
    QuickParts α := b.quickLogBOf (b.ddLogE ten) (b.quickLogParts x)

theorem lnB_ten_ge : 2.30258 ≤ lnB true := by
  have q : |(ln10Q 40 : ℚ) / 2 ^ 40 - 23025850929 / 10 ^ 10| ≤ 1 / 10 ^ 9 := by decide +kernel
  have q' := (Rat.cast_le (K := ℝ)).2 q
  push_cast at q'
  have e := ln10Q_err (W := 40) (by norm_num)
  change _ ≤ log 10
  obtain ⟨e₁, e₂⟩ := abs_le.1 e
  obtain ⟨q₁, q₂⟩ := abs_le.1 q'
  norm_num at *; linarith

/-- **log2 and log10**, for a double x: the roundings at the size of t²/2 make nearly all of the bound. -/
theorem quickLogBParts_near (b : Build) (ten : Bool) {x : ℝ} (hx : IsDouble x) (x₀ : 1 / 2 ^ 1000 ≤ x) (x₁ : x ≤ 2 ^ 1000) :
    (b.quickLogBParts ten x).Near (log x / lnB ten) (if ten then 3.4e-21 else 1.1e-20) (if ten then 9.8e-6 else 3.23e-5) := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := quickLogParts_near b hx x₀ x₁
  obtain ⟨l₁, -, l₃⟩ := lnB_range ten
  have lp : 0 < lnB ten := by linarith
  have C₁ : |1 / lnB ten| ≤ if ten then 0.4343 else 1.4428 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ lp]
    cases ten
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; have := lnB_ten_ge; linarith
  have iB : 0 < 1 / lnB ten := by positivity
  have cn : (b.ddLogE ten).Near (1 / lnB ten) (3 / 2 ^ 105) := by
    have P : (0 : ℝ) < 2 ^ 136 := by positivity
    refine near_fixed b (by norm_num) (δ := 1.1 / 2 ^ 136) (V := 1.4428) ?_ ?_ (by norm_num)
    · rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, mul_comm]; exact logEQ_err ten 136
    · refine C₁.trans ?_; split_ifs <;> norm_num
  set c := b.ddLogE ten
  set M : ℝ := if ten then 0.4343 else 1.4428 with hM
  have M₀ : 0.4343 ≤ M ∧ M ≤ 1.4428 := by rw [hM]; split_ifs <;> norm_num
  have ch : |c.hi| ≤ 1.00001 * M := (cn.hi_le C₁).trans (by norm_num; linarith)
  have cl : |c.lo| ≤ U * (1.00001 * M) := cn.ok.small.trans (by have := U_pos; gcongr)
  have cv : |c.val| ≤ 1.00001 * M := (cn.val_le C₁).trans (by norm_num; linarith)
  have lx : |log x| ≤ 694 := by
    have xp : 0 < x := lt_of_lt_of_le (by positivity) x₀
    have t₂ := log_two_lt_d9
    have up := log_le_log xp x₁
    have lo := log_le_log (by positivity) x₀
    rw [log_pow] at up
    rw [one_div, log_inv, log_pow] at lo
    push_cast at up lo
    rw [abs_le]; constructor <;> linarith
  change (b.quickLogBOf c (b.quickLogParts x)).Near _ _ _
  set v := b.quickLogParts x
  have P : |v.p| ≤ 695 := by
    have t := abs_add_le (v.p + (v.a * v.e + v.r) - log x) (log x - (v.a * v.e + v.r))
    rw [show v.p + (v.a * v.e + v.r) - log x + (log x - (v.a * v.e + v.r)) = v.p by ring] at t
    have := abs_sub (log x) (v.a * v.e + v.r)
    have := abs_add_le (v.a * v.e) v.r
    norm_num at *; linarith
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec h₁ cn.ok.hi
  have ae : |v.a * c.hi * v.e| ≤ 2.22e-5 * (1.00001 * M) := by
    rw [show v.a * c.hi * v.e = v.a * v.e * c.hi by ring]; exact abs_mul_le h₅ ch
  have a₁ : |(b.rnd (v.a * c.hi) - v.a * c.hi) * v.e| ≤ U * (2.22e-5 * (1.00001 * M)) + 2 * η := by
    rw [abs_mul]
    calc _ ≤ (U * |v.a * c.hi| + η) * |v.e| := by gcongr; exact b.rnd_err _
      _ = U * |v.a * c.hi * v.e| + η * |v.e| := by rw [abs_mul (v.a * c.hi) v.e]; ring
      _ ≤ U * (2.22e-5 * (1.00001 * M)) + η * 2 := by have := U_pos; gcongr
      _ = _ := by ring
  have pc : |v.p * c.hi| ≤ 695 * (1.00001 * M) := abs_mul_le P ch
  have pl : |v.p * c.lo| ≤ 695 * (U * (1.00001 * M)) := abs_mul_le P cl
  have rc : |v.r * c.hi| ≤ 1.1e-7 * (1.00001 * M) := abs_mul_le h₆ ch
  have rl : |v.r * c.lo| ≤ 1.1e-7 * (U * (1.00001 * M)) := abs_mul_le h₆ cl
  have al : |v.a * v.e * c.lo| ≤ 2.22e-5 * (U * (1.00001 * M)) := abs_mul_le h₅ cl
  have q₁ := b.rnd_err (v.p * c.lo + (b.twoProd v.p c.hi).lo)
  have q₂ := abs_add_le (v.p * c.lo) (b.twoProd v.p c.hi).lo
  set q := b.rnd (v.p * c.lo + (b.twoProd v.p c.hi).lo) with hq
  have q₃ := abs_sub_abs_le_abs_sub q (v.p * c.lo + (b.twoProd v.p c.hi).lo)
  have r₁ := b.rnd_err (v.r * c.hi + q)
  have r₂ := abs_add_le (v.r * c.hi) q
  set r := b.rnd (v.r * c.hi + q) with hr
  have r₃ := abs_sub_abs_le_abs_sub r (v.r * c.hi + q)
  have s₁ : |(v.p + (v.a * v.e + v.r) - log x) * c.val| ≤ 8e-23 * (1.00001 * M) := abs_mul_le h₇ cv
  have s₂ : |log x * (c.val - 1 / lnB ten)| ≤ 694 * (3 / 2 ^ 105) := abs_mul_le lx cn.err
  have A' := abs_add_le ((b.rnd (v.a * c.hi) - v.a * c.hi) * v.e) (v.a * c.hi * v.e)
  rw [show (b.rnd (v.a * c.hi) - v.a * c.hi) * v.e + v.a * c.hi * v.e = b.rnd (v.a * c.hi) * v.e by ring] at A'
  have size : |r| ≤ 1.1001e-7 * M := by rw [hU] at *; norm_num at *; linarith
  have low := abs_add_le (b.rnd (v.a * c.hi) * v.e) r
  have low' : |b.rnd (v.a * c.hi) * v.e + r| ≤ 2.2312e-5 * M := by rw [hU] at *; norm_num at *; linarith
  have total : |(b.twoProd v.p c.hi).hi + (b.rnd (v.a * c.hi) * v.e + r) - log x / lnB ten| ≤ 5.08e-21 * M := by
    have split : (b.twoProd v.p c.hi).hi + (b.rnd (v.a * c.hi) * v.e + r) - log x / lnB ten
        = ((b.twoProd v.p c.hi).val - v.p * c.hi) + (b.rnd (v.a * c.hi) - v.a * c.hi) * v.e + (r - (v.r * c.hi + q))
          + (q - (v.p * c.lo + (b.twoProd v.p c.hi).lo)) + (v.p + (v.a * v.e + v.r) - log x) * c.val
          + log x * (c.val - 1 / lnB ten) - (v.r * c.lo + v.a * v.e * c.lo) := by
      unfold DD.val; ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))
      (abs_add_le _ _)).trans ?_)
    rw [hU] at *; linarith
  refine ⟨p₁, b.rnd_double _, b.rnd_double _, h₄.trans (by norm_num), ?_, ?_⟩
  · refine low'.trans ?_
    rw [hM]; split_ifs <;> norm_num
  · change |(b.twoProd v.p c.hi).hi + (b.rnd (v.a * c.hi) * v.e + r) - log x / lnB ten|
      + U * (|r| + |b.rnd (v.a * c.hi) * v.e + r|) ≤ _
    have : 5.08e-21 * M + U * (1.1001e-7 * M + 2.2312e-5 * M) ≤ if ten then 3.4e-21 else 1.1e-20 := by
      rw [hM, hU]; split_ifs <;> norm_num
    have : U * (|r| + |b.rnd (v.a * c.hi) * v.e + r|) ≤ U * (1.1001e-7 * M + 2.2312e-5 * M) := by have := U_pos; gcongr
    linarith

/-! ## The call -/

set_option maxHeartbeats 1000000 in
/-- **log2 and log10 store the same result in every build**, under the conditions of `log_determinism`; `qu`
says that the quick kernel of a double goes first. -/
theorem logB_determinism (ten : Bool) {o : Out} {x : ℚ} (hx : 0 < x) {bits W : ℕ} (hb : 1 ≤ bits) (hb' : bits ≤ 1024)
    (x₁ : 2 ^ (-(bits : ℤ)) ≤ (x : ℝ)) (x₂ : (x : ℝ) ≤ 2 ^ (bits : ℤ)) (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64)
    (hW : 16 ≤ W) (hW' : W ≤ 1024) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    (t : TierUse o x W) (hd : t.dbl = true → x.den < 2 ^ 64) (size : LogBSize ten) (ddSize : DdLogBSize ten)
    {inside : Bool} (hin : inside = true → o.Holds (log x / lnB ten)) {qu : Bool} {qMargin qBound limit : ℝ}
    (hqu : qu = true → t.dd = true ∧ QuickConsts o t.lo t.hi qMargin ∧ IsDouble (x : ℝ) ∧ (if ten then 6e-21 else 1.9e-20) ≤ qBound
      ∧ (o.Dyadic → limit ≤ 1 / 2 - 1.0002 * ((if ten then 3.4e-21 else 1.1e-20) * o.factor) - 1.01 / 2 ^ 41))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (logBCall ten x bits W quick).tableEntry o n = some s)
      ∨ (t.dbl = true ∧ (b.fpDecide o (b.logBValue ten size.N (t.rd.double b x)) (logBAttemptBound b size x t.rd)).bind
          (o.finish false) = some s)
      ∨ (t.dd = true ∧ ∃ full, b.ddAnswer o inside t.lo t.hi t.margin (ddLogBValue b ten x t.ddRd full)
          (ddLogBAttemptBound b ddSize x t.ddRd full) = some s)
      ∨ (qu = true ∧ (b.ddAnswer o inside t.lo t.hi qMargin (b.quickPair o (b.pairOf (b.quickLogBParts ten (x : ℝ)))) qBound = some s
        ∨ b.partsAnswer o inside limit (b.quickLogBParts ten (x : ℝ)) = some s))) (b₁ b₂ : Build) :
    (logBCall ten x bits W quick).result o fast b₁ = (logBCall ten x bits W quick).result o fast b₂ := by
  have kernel : t.dbl = true → ∀ b, KernelResult (b.logBValue ten size.N (t.rd.double b x)) (logBAttemptBound b size x t.rd)
      (log x / lnB ten) := fun hb b => logB_kernel b size x₃ x₄ (t.hdbl hb).2
  obtain ⟨l₁, l₂, -⟩ := lnB_range ten
  have lp : 0 < lnB ten := by linarith
  have size₁ : bits.size ≤ 11 := Nat.size_le.2 (by omega)
  have size₀ : bits < 2 ^ bits.size := Nat.lt_size_self bits
  have holds : ∀ V, 16 ≤ V → V ≤ 4096 → (logBCore ten bits x V).Holds (log x / lnB ten) := fun V h h' =>
    logBCore_holds ten h (by omega) hb hx x₁ x₂
  have top : ∀ V ∈ precisions W bits, V ≤ 4096 := fun V h => mem_precisions_le hW' h
  refine one_input_quick t kernel (fun hb b full => ddLogB_result b ddSize x₃ x₄ (t.hdd hb).2.1 full)
    (fun r h => ?_) (fun s h j hj => ?_) (fun hz => ?_) (inside := inside) hin (qu := qu) (v := fun b => b.quickLogBParts ten (x : ℝ))
    (qMargin := qMargin) (qBound := fun _ => qBound) (limit := fun _ => limit) (fun hb => ?_) hf b₁ b₂
  · -- a power of B
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (show (logBExact ten x).map (fun k : ℤ => (k : ℚ)) = some r from h)
    change log x / lnB ten = ((k : ℚ) : ℝ)
    have e := logBExact_eq hk
    rw [Rat.cast_intCast, e, mul_div_cancel_right₀ _ lp.ne']
  · simp only [logBCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (holds V (mem_precisions hW hV) (top V hV)) hj
    exact hq V
  · refine ⟨_, List.mem_map.2 ⟨4 * W, by unfold precisions; simp, rfl⟩, rfl, ?_⟩
    have h1 : x ≠ 1 := fun h => by
      change (logBExact ten x).map (fun k : ℤ => (k : ℚ)) = none at hz
      rw [h, logBExact_one] at hz
      cases hz
    have er := logExact_error hx x₁ x₂ (4 * W + 10 + bits.size)
    set a := logBCore ten bits x (4 * W) with ha
    have sc : a.scale = ((4 * W + 10 + bits.size : ℕ) : ℤ) := rfl
    have ae : a.error = 2 * (logExact (4 * W + 10 + bits.size) x).2 + 2 + bits := rfl
    have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
    have δ : 2 * (a.error : ℝ) * 2 ^ (-a.scale) ≤ 78 * 2 ^ (-((4 * W + 10 : ℕ) : ℤ)) := by
      have : 2 * a.error ≤ 78 * 2 ^ bits.size := by omega
      have : 2 * (a.error : ℝ) ≤ 78 * 2 ^ bits.size := by exact_mod_cast this
      have split : (2 : ℝ) ^ (-a.scale) * 2 ^ bits.size = 2 ^ (-((4 * W + 10 : ℕ) : ℤ)) := by
        rw [sc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      calc _ ≤ 78 * 2 ^ bits.size * (2 : ℝ) ^ (-a.scale) := by gcongr
        _ = _ := by rw [← split]; ring
    refine resolves_far t kernel (holds (4 * W) (by omega) (by omega)) (show a.error ≠ 2 ^ 64 - 1 by rw [ae]; omega) ?_ (fun hb => ?_)
    · calc _ ≤ 78 * (2 : ℝ) ^ (-((4 * W + 10 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
        _ = 78 * (2 : ℝ) ^ (-((4 * W + 10 : ℕ) : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num)]; ring
        _ ≤ 78 * (2 : ℝ) ^ (-67 : ℤ) := by gcongr <;> [norm_num; omega]
        _ ≤ _ := by norm_num
    · have far := log_far hx h1 (hd hb)
      rw [abs_div, abs_of_pos lp, lt_div_iff₀ lp]
      calc _ ≤ 78 * (2 : ℝ) ^ (-((4 * W + 10 : ℕ) : ℤ)) * 2.3026 := by gcongr
        _ ≤ 78 * (2 : ℝ) ^ (-74 : ℤ) * 2.3026 := by gcongr <;> [norm_num; omega]
        _ < 1 / 2 ^ 65 := by norm_num
        _ ≤ _ := far
  · obtain ⟨h₀, hc, dx, h₁, h₂⟩ := hqu hb
    have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
    clear hW' hf' hq x₁ x₂ hf
    have near := fun b : Build => quickLogBParts_near b ten dx (le_trans (by gcongr <;> norm_num) x₃) (x₄.trans (by gcongr <;> norm_num))
    refine ⟨h₀, hc, fun b => ⟨_, _, near b, ?_, ((near b).pair b).trans ?_, h₂⟩⟩
    · refine le_trans ?_ h₁
      rw [U_val]; split_ifs <;> norm_num at * <;> linarith
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      split_ifs <;> norm_num at * <;> linarith

end Libq
