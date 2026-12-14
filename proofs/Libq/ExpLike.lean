module

public import Libq.Exp
public import Libq.Tiers

/-!
# Functions with a relative error

What exp, exp2, the hyperbolics and pow share on each tier: a positive result within a relative bound, whose argument
moves it by no more than itself, and an interval of the integer path that is narrow relatively.
-/

@[expose] public section

namespace Libq
open Real

/-- e^(c·x) with 0 ≤ c ≤ 1: exp, and exp2 with c = ln 2. -/
theorem exp_mul_move {c x x' X : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (h : |x' - x| ≤ X) (hX : X ≤ 1 / 1000) :
    |exp (c * x') - exp (c * x)| ≤ exp (c * x') * (1.001 * X) := by
  have X₀ := (abs_nonneg _).trans h
  have e : exp (c * x') - exp (c * x) = -(exp (c * x') * (exp (c * (x - x')) - 1)) := by
    rw [mul_sub, ← exp_add]; ring_nf
  have d : |c * (x - x')| ≤ X := by
    rw [abs_mul, abs_of_nonneg hc, abs_sub_comm]
    calc _ ≤ 1 * X := by gcongr
      _ = X := one_mul X
  have m := abs_exp_sub_one_le (d.trans hX)
  rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
  gcongr; exact m.trans (by gcongr)

/-! ## The double tier -/

/-- A kernel of relative bound `Rel`, with the bound `Rel·v + tiny` and the slope |v|. -/
theorem expLike_fp (b : Build) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) {c v Rel : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hv : IsDouble v) (v₀ : 0 ≤ v) (hx : |rd.double b x| ≤ 1100) (rU : 1.4 * U ≤ Rel)
    (close : |v - exp (c * rd.double b x)| ≤ 1.162 * (Rel * v) + 4 * η) (top : exp (c * rd.double b x) ≤ 1.001 * v + 4 * η) :
    KernelResult v (b.fpInputBound rd (b.expBound Rel v) (rd.double b x) |v|) (exp (c * x)) := by
  have R₀ : 0 ≤ Rel := le_trans (by have := U_pos; positivity) rU
  obtain ⟨t₁, t₂⟩ := expBound_ge b R₀ v₀
  have hη := η_pos
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have Uv : 1.4 * (U * v) ≤ Rel * v := by rw [← mul_assoc]; gcongr
  have UV₀ : 0 ≤ U * v := mul_nonneg U_pos.le v₀
  have va : |v| = v := abs_of_nonneg v₀
  have ηU : η ≤ 1 / 1000000 * U * U := by have := Build.η_le_U; linarith
  have ηv : η * v ≤ 1 / 1000000 * (U * v) := by
    have : η * v ≤ 1 / 1000000 * U * U * v := by gcongr
    have u₁ : U ≤ 1 := by rw [U_val]; norm_num
    have u₀ := U_pos
    have : 1 / 1000000 * U * U * v ≤ 1 / 1000000 * U * 1 * v := by gcongr
    linarith
  refine fp_result b (f := fun t => exp (c * t)) hrd hv (b.rnd_double _) t₁ (by rw [va]; linarith) (abs_nonneg _)
    (by rw [va]; linarith) (by linarith) (fun near => ?_)
  set X := 1 / 2 ^ 50 * |rd.double b x|
  have X₀ : 0 ≤ X := by positivity
  have X₁ : X ≤ 1 / 1000 := by
    change 1 / 2 ^ 50 * |rd.double b x| ≤ _
    calc _ ≤ 1 / 2 ^ 50 * (1100 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  refine (exp_mul_move hc hc' near X₁).trans ?_
  rw [va]
  have Xv : 0 ≤ X * v := by positivity
  have : exp (c * rd.double b x) * (1.001 * X) ≤ (1.001 * v + 4 * η) * (1.001 * X) := by gcongr
  have : η * X ≤ η * (1 / 1000) := by gcongr
  linarith

/-! ## The double-double tier -/

/-- `R·v + tiny` as the code rounds it, from below. -/
theorem relTiny_ge (b : Build) (n : ℕ) {R v : ℝ} (hR : 0 ≤ R) (hv : 0 ≤ v) :
    0.9999 * (R * v) + 990 * η ≤ b.rnd (b.prod n R v + 1 / 2 ^ 500) := by
  have hη := η_pos
  have tiny := tiny_η
  have a₁ := prod_ge b n hR hv
  have Rv : 0 ≤ R * v := by positivity
  generalize (1 : ℝ) / 2 ^ 500 = τ at *
  have q₀ : 0 ≤ b.prod n R v + τ := by rw [U_val] at a₁; linarith
  have a₂ := rnd_ge b q₀
  rw [U_val] at *; linarith

/-- A kernel within `1.011·K·v + η` of e^(c·X), `K` its relative bound, and a computed bound of at least `0.999·K·v`. -/
theorem expLike_dd (b : Build) {x : ℚ} {rd : DdReading} (hrd : rd.Fits x) {c K B : ℝ} {v : DD ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hX : |(b.ddRead (x : ℝ) rd).hi| ≤ 1100) (hv : v.Ok) (v₀ : 2 ^ (-1015 : ℤ) ≤ v.hi) (K₀ : 19 / 2 ^ 106 ≤ K) (K₁ : K ≤ 1e-3)
    (close : |v.val - exp (c * (b.ddRead (x : ℝ) rd).val)| ≤ 1.011 * K * v.hi + η)
    (hB : 0.999 * (K * v.hi) + 980 * η ≤ B) :
    DdResult v (b.ddInputBound rd B (b.ddRead (x : ℝ) rd).hi |v.hi|) (exp (c * x)) := by
  have hU := U_val
  have hη := η_pos
  have vp : 0 < v.hi := lt_of_lt_of_le (by positivity) v₀
  have va : |v.hi| = v.hi := abs_of_pos vp
  have Kp : 0 < K := lt_of_lt_of_le (by positivity) K₀
  have Kv : 0 ≤ K * v.hi := by positivity
  have ηK : 500 * η * v.hi ≤ 1e-6 * (K * v.hi) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ vp.le
    have := η_le_200
    norm_num at this K₀; linarith
  set X := b.ddRead (x : ℝ) rd
  have ρ₁ : ((rd.rel : ℚ) : ℝ) * |X.hi| ≤ 1e-20 := by
    rcases rd.rel_cases with h | h
    · rw [h]; norm_num
    · rw [h]
      calc _ ≤ 1 / (2 : ℝ) ^ 100 * 1100 := by gcongr
        _ ≤ _ := by norm_num
  refine dd_result b (f := fun t => exp (c * t)) hrd hv (A := 1.011 * K * v.hi + η) (by positivity) close (by linarith)
    (abs_nonneg _) (by rw [va]; linarith) (fun near => ?_)
  have ρ₀ := (abs_nonneg _).trans near
  set ρ := ((rd.rel : ℚ) : ℝ) * |X.hi|
  refine (exp_mul_move hc hc' near (ρ₁.trans (by norm_num))).trans ?_
  rw [va]
  have ηv : η ≤ 1e-9 * v.hi := by
    have e : η * 2 ^ 60 = 2 ^ (-1015 : ℤ) := by
      unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [← e] at v₀
    norm_num at v₀; linarith
  have val : |v.val| ≤ 1.001 * v.hi := by have := hv.val_le; rw [va, hU] at this; linarith
  have eX : exp (c * X.val) ≤ 1.0031 * v.hi := by
    have h₁ := (abs_le.1 close).1
    have h₂ : K * v.hi ≤ 1e-3 * v.hi := by gcongr
    linarith [le_abs_self v.val]
  have ρv : 0 ≤ ρ * v.hi := by positivity
  calc exp (c * X.val) * (1.001 * ρ) ≤ (1.0031 * v.hi) * (1.001 * ρ) := by gcongr
    _ = 1.0041031 * (ρ * v.hi) := by ring
    _ ≤ _ := by linarith

/-! ## The integer path -/

/-- An interval of the integer path narrow enough for both tiers: `KMax + W + 60` bits of the result. -/
theorem resolves_rel {o : Out} {x : ℚ} {W : ℕ} (t : TierUse o x W) {y : ℝ} {value bound : Build → ℝ}
    (kernel : t.dbl = true → ∀ b, KernelResult (value b) (bound b) y) {a : Approx} {KMax : ℕ} (y₀ : 0 < y)
    (top : y ≤ 2 ^ (KMax + 1)) (h₁ : a.Holds y) (h₂ : a.error ≠ 2 ^ 64 - 1)
    (h₃ : 2 * (a.error : ℝ) * 2 ^ (-a.scale) ≤ 2 ^ (-((KMax + W + 60 : ℕ) : ℤ)) * y) : t.Resolves y bound a := by
  refine .inr ⟨h₁, h₂, fun hb b => h₃.trans ?_, fun hb => ?_⟩
  · obtain ⟨-, k₂, k₃, k₄⟩ := kernel hb b
    have B₀ : 0 < bound b := lt_of_lt_of_le (by positivity) k₂
    have near : y ≤ |value b| + 1.2 * bound b := by
      have := (abs_le.1 k₄).1; linarith [le_abs_self (value b)]
    have : U * y ≤ 1.01 * bound b := by
      have : U * y ≤ U * (|value b| + 1.2 * bound b) := by have := U_pos; gcongr
      rw [U_val] at *; linarith
    have p : (2 : ℝ) ^ (-((KMax + W + 60 : ℕ) : ℤ)) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℝ) ^ (-60 : ℤ) * y := by gcongr
      _ ≤ _ := by rw [U_val] at this; norm_num at this ⊢; linarith
  · obtain ⟨-, -, hf⟩ := t.hdd hb
    have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
    calc _ ≤ (2 : ℝ) ^ (-((KMax + W + 60 : ℕ) : ℤ)) * 2 ^ (KMax + 1) * 2 ^ ((W : ℤ) - 9) := by
          refine mul_le_mul (h₃.trans ?_) hf f₀ (by positivity); gcongr
      _ = 2 ^ (-68 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      _ ≤ _ := by rw [U_val]; norm_num

/-- A stand-in past `2^KMax` stores what any value from there on does. -/
theorem standIn_store {o : Out} {KMax : ℕ} {y : ℝ} (hK : o.policy = .wrap → y < 2 ^ KMax)
    (hK' : o.policy ≠ .wrap → (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax)) (h : 2 ^ KMax ≤ y) :
    o.store (o.exactIndex 1 (-(KMax + 2 : ℤ))) = o.correct y := by
  have hw : o.policy ≠ .wrap := fun hw => absurd (hK hw) (not_lt.2 h)
  have last := hK' hw
  have past : ∀ y : ℝ, 2 ^ KMax ≤ y → o.last < round o.mode (o.index y) := fun y hy => by
    have h₁ := round_mono o.mode (last.trans (o.index_mono hy))
    have h₂ := round_int o.mode (o.last + 1)
    push_cast at h₂
    rw [h₂] at h₁; omega
  have p₁ := past _ h
  have p₂ : o.last < o.exactIndex 1 (-(KMax + 2 : ℤ)) := by
    rw [o.exactIndex_eq]
    refine past _ ?_
    simp only [Int.cast_one, one_mul, neg_neg]
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hr := o.hr
  unfold Out.correct Out.store
  rw [ite_eq_right (by omega), ite_eq_left p₂, ite_eq_right (by omega), ite_eq_left p₁]
  cases hp : o.policy <;> simp_all

end Libq
