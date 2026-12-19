module

public import Libq.Sqrt

/-!
# cbrt on the double tier

`pow_k::cbrt` (include/q/math/detail/fp.hpp): ∛|x| = e^(ln|x|/3), with the logarithm as a double or, for fine outputs, as a
pair that a third as a pair multiplies.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `third` and `third_lo`. -/
def thirdHi : ℚ := 0x15555555555555 / 2 ^ 54
def thirdLo : ℚ := 0x15555555555555 / 2 ^ 108

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

/-- The exponent ln(a)/3 and its low part. -/
def cbrtExponent (fine : Bool) (M : ℕ) (a : α) : α × α :=
  if fine then
    let l := b.logHL a
    let y := b.rnd (l.hi * (thirdHi : α))
    (y, b.rnd (b.rnd (l.hi * (thirdHi : α) - y) + b.rnd (b.prod 76 l.hi (thirdLo : α) + b.prod 77 l.lo (thirdHi : α))))
  else (b.rnd (b.logValue M a * (thirdHi : α)), 0)

def cbrtMag (fine : Bool) (N M : ℕ) (a : α) : α :=
  let y := b.cbrtExponent fine M a
  if fine then b.expValueLo N y.1 y.2 else b.expValue N y.1

/-- `cbrt(x, bound)`. -/
def cbrtValue (fine : Bool) (N M : ℕ) (x : α) : α :=
  if x = 0 then 0 else if x < 0 then -b.cbrtMag fine N M |x| else b.cbrtMag fine N M |x|
def cbrtBound (fine : Bool) (N M : ℕ) (ERel YRel x : α) : α :=
  if x = 0 then 0 else b.powBound ERel YRel (b.cbrtMag fine N M |x|) (b.cbrtExponent fine M |x|).1
end Machine

/-! ## The exponent -/

theorem third_facts : ((thirdHi : ℚ) : ℝ) = 6004799503160661 / 18014398509481984
    ∧ ((thirdLo : ℚ) : ℝ) = 6004799503160661 / 324518553658426726783156020576256 := by
  constructor <;> norm_num [thirdHi, thirdLo]

theorem cbrtExponent_err (b : Build) (fine : Bool) {M : ℕ} (h₁ : 2 ≤ M) (h₂ : M ≤ 9) {a : ℝ} (ha : IsDouble a) (a₀ : 0 < a)
    (hL : |log a| ≤ 1000) :
    |(b.cbrtExponent fine M a).2| ≤ 4 * (U * |(b.cbrtExponent fine M a).1|) + 20 * η
      ∧ |(b.cbrtExponent fine M a).1 + (b.cbrtExponent fine M a).2 - log a / 3|
        ≤ 1.18 * ((powYRel fine M : ℚ) : ℝ) * |(b.cbrtExponent fine M a).1| + 100 * η := by
  have hU := U_val
  have hη := η_pos
  have ηU := Build.η_le_U
  obtain ⟨t₁, t₂⟩ := third_facts
  have P₀ := powYRel_nonneg fine h₁ h₂
  cases fine
  · have l := logValue_err b h₁ h₂ ha a₀
    have R₁ : ((logRel M : ℚ) : ℝ) ≤ ((1 / 5000 : ℚ) : ℝ) := by exact_mod_cast (logRel_facts h₁ h₂).2.2
    have Y : ((powYRel false M : ℚ) : ℝ) = ((logRel M : ℚ) : ℝ) + 2 * U := by
      unfold powYRel; rw [ite_eq_right (by simp)]; push_cast; rw [u_cast]
    rw [Y] at P₀ ⊢
    unfold Machine.cbrtExponent
    rw [ite_eq_right (by simp)]
    dsimp only
    push_cast at R₁
    set w := b.logValue M a
    set R := ((logRel M : ℚ) : ℝ)
    have s := b.rnd_err (w * ((thirdHi : ℚ) : ℝ))
    set y := b.rnd (w * ((thirdHi : ℚ) : ℝ))
    have y₀ := abs_nonneg y
    have w₀ := abs_nonneg w
    rw [abs_mul, t₁, abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 18014398509481984)] at s
    refine ⟨by rw [abs_zero]; have := U_pos; positivity, ?_⟩
    have wy : |w| ≤ 3.00001 * |y| + 4 * η := by
      have : |w * (6004799503160661 / 18014398509481984)| ≤ |y| + |y - w * (6004799503160661 / 18014398509481984)| := by
        calc _ = |y - (y - w * (6004799503160661 / 18014398509481984))| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 18014398509481984)] at this
      rw [hU] at s; linarith
    have e : y + 0 - log a / 3 = (y - w * (6004799503160661 / 18014398509481984))
        - w * (1 / 3 - 6004799503160661 / 18014398509481984) + (w - log a) / 3 := by ring
    have c : |w * (1 / 3 - 6004799503160661 / 18014398509481984)| ≤ |w| * (1 / 54043195528445952) := by
      rw [abs_mul]; gcongr; norm_num [abs_le]
    have c' : |(w - log a) / 3| ≤ (1.17 * R * |w| + 5 * η) / 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
    have R₀ : 0 ≤ R + 2 * U := P₀
    have Rw : (R + 2 * U) * |w| ≤ (R + 2 * U) * (3.00001 * |y| + 4 * η) := by gcongr
    have Rη : (R + 2 * U) * η ≤ 1 * η := by gcongr; rw [hU]; linarith
    have Ry : 0 ≤ (R + 2 * U) * |y| := by positivity
    rw [e]
    refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    rw [hU] at *; linarith
  · obtain ⟨o, l⟩ := logHL_err b a₀ ha (hL.trans (by norm_num))
    have R₁ : ((hlRel : ℚ) : ℝ) ≤ ((14 / 100 * u : ℚ) : ℝ) := by exact_mod_cast splitRel_facts.2.2.1
    have R₀ : ((0 : ℚ) : ℝ) ≤ ((hlRel : ℚ) : ℝ) := by
      have h := splitRel_facts
      have : (0 : ℚ) ≤ 10 / 100 * u := by unfold u; norm_num
      exact_mod_cast this.trans (h.2.1.trans h.1)
    have Y : ((powYRel true M : ℚ) : ℝ) = ((hlRel : ℚ) : ℝ) + 8 * U ^ 2 := by
      unfold powYRel; rw [ite_eq_left rfl]; push_cast; rw [u_cast]
    push_cast at R₁ R₀
    rw [u_cast] at R₁
    rw [Y]
    unfold Machine.cbrtExponent
    rw [ite_eq_left rfl]
    dsimp only
    have lo₁ := o.small
    change |(b.logHL a).hi + (b.logHL a).lo - log a| ≤ _ at l
    set R := ((hlRel : ℚ) : ℝ)
    set h := (b.logHL a).hi
    set lo := (b.logHL a).lo
    set L := log a
    rw [t₁, t₂]
    have c₁ : (0 : ℝ) < 6004799503160661 / 18014398509481984 := by norm_num
    have c₂ : (0 : ℝ) < 6004799503160661 / 324518553658426726783156020576256 := by norm_num
    have s := b.rnd_err (h * (6004799503160661 / 18014398509481984))
    set y := b.rnd (h * (6004799503160661 / 18014398509481984))
    have e₁ := b.rnd_err (h * (6004799503160661 / 18014398509481984) - y)
    set d := b.rnd (h * (6004799503160661 / 18014398509481984) - y)
    have e₂ := b.prod_err 76 h (6004799503160661 / 324518553658426726783156020576256)
    set p₁ := b.prod 76 h (6004799503160661 / 324518553658426726783156020576256)
    have e₃ := b.prod_err 77 lo (6004799503160661 / 18014398509481984)
    set p₂ := b.prod 77 lo (6004799503160661 / 18014398509481984)
    have e₄ := b.rnd_err (p₁ + p₂)
    set q := b.rnd (p₁ + p₂)
    have e₅ := b.rnd_err (d + q)
    set r := b.rnd (d + q)
    have y₀ := abs_nonneg y
    have h₀ := abs_nonneg h
    have f₂ : |h * (6004799503160661 / 324518553658426726783156020576256)| = |h| * (6004799503160661 / 324518553658426726783156020576256) := by
      rw [abs_mul, abs_of_pos c₂]
    have f₃ : |lo * (6004799503160661 / 18014398509481984)| = |lo| * (6004799503160661 / 18014398509481984) := by
      rw [abs_mul, abs_of_pos c₁]
    have f₁ : |h * (6004799503160661 / 18014398509481984)| = |h| * (6004799503160661 / 18014398509481984) := by
      rw [abs_mul, abs_of_pos c₁]
    have hy : |h| ≤ 3.00001 * |y| + 4 * η := by
      have : |h * (6004799503160661 / 18014398509481984)| ≤ |y| + |y - h * (6004799503160661 / 18014398509481984)| := by
        calc _ = |y - (y - h * (6004799503160661 / 18014398509481984))| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      rw [f₁] at this s; rw [hU] at s; linarith
    rw [f₁] at s
    rw [f₂] at e₂
    rw [f₃] at e₃
    rw [abs_sub_comm] at s
    have tri : ∀ u v : ℝ, |u| ≤ |v| + |u - v| := fun u v => by
      calc |u| = |v + (u - v)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have g₁ := tri d (h * (6004799503160661 / 18014398509481984) - y)
    have g₂ := tri p₁ (h * (6004799503160661 / 324518553658426726783156020576256))
    have g₃ := tri p₂ (lo * (6004799503160661 / 18014398509481984))
    have g₄ := tri q (p₁ + p₂)
    have g₅ := tri r (d + q)
    have g₆ := abs_add_le p₁ p₂
    have g₇ := abs_add_le d q
    rw [f₂] at g₂
    rw [f₃] at g₃
    refine ⟨by rw [hU] at *; linarith, ?_⟩
    have L₁ : |L| ≤ 1.0001 * |h| + 61 * η := by
      have a : |L| ≤ |h| + |lo| + |h + lo - L| := by
        calc |L| = |h + lo - (h + lo - L)| := by congr 1; ring
          _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have : 1.03 * R * |L| ≤ 0.00001 * |L| := by gcongr; rw [hU] at R₁; linarith
      rw [hU] at lo₁; linarith
    have RL : R * |L| ≤ R * (3.0004 * |y| + 66 * η) := by gcongr; linarith
    have Rη : R * η ≤ 1e-9 * η := by gcongr; rw [hU] at R₁; linarith
    have Ry : 0 ≤ R * |y| := by positivity
    have e : y + r - L / 3 = (r - (d + q)) + (d - (h * (6004799503160661 / 18014398509481984) - y)) + (q - (p₁ + p₂))
        + (p₁ - h * (6004799503160661 / 324518553658426726783156020576256)) + (p₂ - lo * (6004799503160661 / 18014398509481984))
        - h * (1 / 3 - 6004799503160661 / 18014398509481984 - 6004799503160661 / 324518553658426726783156020576256)
        - lo * (1 / 3 - 6004799503160661 / 18014398509481984) + (h + lo - L) / 3 := by ring
    have k₁ : |h * (1 / 3 - 6004799503160661 / 18014398509481984 - 6004799503160661 / 324518553658426726783156020576256)|
        ≤ |h| * (1 / 649037107316853453566312041152512) := by
      rw [abs_mul]; gcongr; norm_num [abs_le]
    have k₂ : |lo * (1 / 3 - 6004799503160661 / 18014398509481984)| ≤ |lo| * (1 / 54043195528445952) := by
      rw [abs_mul]; gcongr; norm_num [abs_le]
    have k₃ : |(h + lo - L) / 3| ≤ (1.03 * R * |L| + 60 * η) / 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
    rw [e]
    have t : ∀ a b c d e f g h : ℝ, |a + b + c + d + e - f - g + h| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| :=
      fun a b c d e f g h => by
        have h₁ := abs_add_le (a + b + c + d + e - f - g) h
        have h₂ := abs_sub (a + b + c + d + e - f) g
        have h₃ := abs_sub (a + b + c + d + e) f
        have h₄ := abs_add_le (a + b + c + d) e
        have h₅ := abs_add_le (a + b + c) d
        have h₆ := abs_add_le (a + b) c
        have h₇ := abs_add_le a b
        linarith
    refine (t _ _ _ _ _ _ _ _).trans ?_
    rw [hU] at *; linarith

/-! ## The kernel -/

theorem KernelResult.neg {v B y : ℝ} (h : KernelResult v B y) : KernelResult (-v) B (-y) :=
  ⟨h.double.neg, h.bound_ge, by rw [abs_neg]; exact h.rel, by rw [← neg_sub', abs_neg]; exact h.close⟩

/-- What an inexact input adds for a value as large as x itself, relatively: 2^-50·|v|, from below. -/
theorem slopeBound_ge (b : Build) {B X v : ℝ} (dB : IsDouble B) (hB : 0 ≤ B) (X₁ : 1 / 2 ^ 70 ≤ |X|) (X₂ : |X| ≤ 2 ^ 70)
    (v₁ : 1 / 2 ^ 70 ≤ |v|) :
    B ≤ b.rnd (B + b.prod 12 (b.rnd (1 / 2 ^ 50 * |X|)) |b.rnd (v / X)|)
      ∧ 0.999 * (B + 1 / 2 ^ 50 * |v|) ≤ b.rnd (B + b.prod 12 (b.rnd (1 / 2 ^ 50 * |X|)) |b.rnd (v / X)|) := by
  have hU := U_val
  have hη := η_pos
  have ηs := small_facts
  have Xp : 0 < |X| := lt_of_lt_of_le (by positivity) X₁
  have X₀ : X ≠ 0 := abs_pos.1 Xp
  have P₀ : 0 ≤ 1 / 2 ^ 50 * |X| := by positivity
  have a₁ := rnd_ge b P₀
  have A₀ := b.rnd_nonneg P₀
  have q : |v / X| * |X| = |v| := by rw [← abs_mul]; congr 1; field_simp
  have q₁ : 1 / 2 ^ 140 ≤ |v / X| := by
    rw [abs_div, le_div_iff₀ Xp]
    norm_num at X₂ v₁ ⊢; linarith
  have a₂ := (abs_le.1 (b.rnd_err (v / X))).1
  have a₃ := (abs_le.1 (b.rnd_err (v / X))).2
  have Q₁ : 0.9999999 * |v / X| ≤ |b.rnd (v / X)| := by
    have : |v / X| ≤ |b.rnd (v / X)| + |b.rnd (v / X) - v / X| := by
      calc |v / X| = |b.rnd (v / X) - (b.rnd (v / X) - v / X)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have e := b.rnd_err (v / X)
    rw [hU] at e; norm_num at ηs q₁ ⊢; linarith
  have Q₀ := abs_nonneg (b.rnd (v / X))
  set A := b.rnd (1 / 2 ^ 50 * |X|)
  set Q := |b.rnd (v / X)|
  have A₁ : 0.9999999 * (1 / 2 ^ 50 * |X|) ≤ A := by rw [hU] at a₁; norm_num at ηs X₁ a₁ ⊢; linarith
  have p₀ : 0 ≤ b.prod 12 A Q := by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  have a₄ := prod_ge b 12 A₀ Q₀
  have a₅ := rnd_ge b (add_nonneg hB p₀)
  have AQ : 0.9999999 * (1 / 2 ^ 50 * |X|) * (0.9999999 * |v / X|) ≤ A * Q := by gcongr
  have e : 0.9999999 * (1 / 2 ^ 50 * |X|) * (0.9999999 * |v / X|) = 0.99999980000001 * (1 / 2 ^ 50 * |v|) := by rw [← q]; ring
  rw [e] at AQ
  constructor
  · calc B = b.rnd B := (b.rnd_eq dB).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · rw [hU] at a₄ a₅; norm_num at ηs v₁ AQ ⊢; linarith

theorem cbrt_exp {x : ℝ} (hx : 0 < x) : cbrt x = exp (log x / 3) := by
  refine cbrt_eq ?_
  rw [← exp_nat_mul]; push_cast
  rw [show 3 * (log x / 3) = log x by ring, exp_log hx]

/-- The call's value and bound on the double tier: `cbrt` with the slope |v/x|. -/
noncomputable def cbrtFpValue (b : Build) (size : PowSize) (x : ℚ) (rd : Reading) : ℝ :=
  b.cbrtValue size.fine size.N size.M (rd.double b x)
noncomputable def cbrtFpBound (b : Build) (size : PowSize) (x : ℚ) (rd : Reading) : ℝ :=
  let X := rd.double b x
  b.fpInputBound rd (b.cbrtBound size.fine size.N size.M size.ERel size.YRel X) X
    |if X = 0 then 0 else b.rnd (cbrtFpValue b size x rd / X)|

set_option maxHeartbeats 1000000 in
/-- **cbrt on the double tier**, for |x| from 2^-64 to 2^64. -/
theorem cbrt_kernel (b : Build) (size : PowSize) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) (x₀ : 1 / 2 ^ 64 ≤ |(x : ℝ)|)
    (x₁ : |(x : ℝ)| ≤ 2 ^ 64) : KernelResult (cbrtFpValue b size x rd) (cbrtFpBound b size x rd) (cbrt x)
      ∧ |cbrtFpValue b size x rd - cbrt x| + 0.075 * (U * |cbrtFpValue b size x rd|) ≤ 5 / 4 * cbrtFpBound b size x rd := by
  have hU := U_val
  have hη := η_pos
  have ηU := Build.η_le_U
  have ηs := small_facts
  obtain ⟨dX, n, r₀, r₁⟩ := reading_near b hrd
  -- what is read has the input's sign, and nearly its size
  have rX : ((rd.rel : ℚ) : ℝ) * |rd.double b x| ≤ 1 / 2 ^ 50 * |rd.double b x| := by gcongr
  have near : |rd.double b x - x| ≤ 1 / 2 ^ 50 * |rd.double b x| := n.trans rX
  have Xx := abs_le.1 ((abs_abs_sub_abs_le_abs_sub (rd.double b x) (x : ℝ)).trans near)
  have X₁ : 1 / 2 ^ 65 ≤ |rd.double b x| := by norm_num at Xx x₀ ⊢; linarith [Xx.1]
  have X₂ : |rd.double b x| ≤ 2 ^ 65 := by norm_num at Xx x₁ ⊢; linarith [Xx.2]
  have Xp : 0 < |rd.double b x| := lt_of_lt_of_le (by positivity) X₁
  have X₀ := abs_pos.1 Xp
  have xp : 0 < |(x : ℝ)| := lt_of_lt_of_le (by positivity) x₀
  have sign : rd.double b x < 0 ↔ (x : ℝ) < 0 := by
    have a := abs_le.1 near
    norm_num at a
    constructor
    · intro h; rw [abs_of_neg h] at a; linarith [a.1]
    · intro h; by_contra hc; rw [abs_of_nonneg (not_lt.1 hc)] at a; linarith [a.1]
  have da : IsDouble |rd.double b x| := by
    rcases le_total 0 (rd.double b x) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact dX.neg
  have La : abs (log |rd.double b x|) ≤ 50 := by
    have l := log_two_lt_d9
    have l₀ := log_two_gt_d9
    have a₁ := log_le_log Xp X₂
    have a₂ := log_le_log (by positivity) X₁
    rw [log_pow] at a₁
    rw [one_div, log_inv, log_pow] at a₂
    push_cast at a₁ a₂
    rw [abs_le]; constructor <;> linarith
  have mvL := log_round xp Xp (by
    calc abs (|rd.double b x| - |(x : ℝ)|) ≤ |rd.double b x - x| := abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ _ := n) (r₁.trans (by norm_num))
  obtain ⟨fine, N, M, R, Q, ⟨n₁, n₂⟩, ⟨m₁, m₂⟩, hR, hQ, top⟩ := size
  have R₁ := powSize_rel n₁ n₂ hR
  have P₀ := powYRel_nonneg fine m₁ m₂
  have Q₀ : 0 ≤ Q := by linarith
  have R₀ : 0 ≤ R := le_trans (by have := U_pos; positivity) R₁
  obtain ⟨lo₁, e⟩ := cbrtExponent_err b fine m₁ m₂ da Xp (La.trans (by norm_num))
  have yd : IsDouble (b.cbrtExponent fine M |rd.double b x|).1 := by
    unfold Machine.cbrtExponent; split_ifs <;> exact b.rnd_double _
  have vX : cbrtFpValue b ⟨fine, N, M, R, Q, ⟨n₁, n₂⟩, ⟨m₁, m₂⟩, hR, hQ, top⟩ x rd
      = if rd.double b x < 0 then -b.cbrtMag fine N M |rd.double b x| else b.cbrtMag fine N M |rd.double b x| := by
    unfold cbrtFpValue Machine.cbrtValue; rw [ite_eq_right X₀]
  have BX : cbrtFpBound b ⟨fine, N, M, R, Q, ⟨n₁, n₂⟩, ⟨m₁, m₂⟩, hR, hQ, top⟩ x rd
      = b.fpInputBound rd (b.powBound R Q (b.cbrtMag fine N M |rd.double b x|) (b.cbrtExponent fine M |rd.double b x|).1)
        (rd.double b x) |b.rnd (cbrtFpValue b ⟨fine, N, M, R, Q, ⟨n₁, n₂⟩, ⟨m₁, m₂⟩, hR, hQ, top⟩ x rd / rd.double b x)| := by
    unfold cbrtFpBound Machine.cbrtBound; dsimp only; rw [ite_eq_right X₀, ite_eq_right X₀]
  set v := cbrtFpValue b ⟨fine, N, M, R, Q, ⟨n₁, n₂⟩, ⟨m₁, m₂⟩, hR, hQ, top⟩ x rd
  set B := cbrtFpBound b ⟨fine, N, M, R, Q, ⟨n₁, n₂⟩, ⟨m₁, m₂⟩, hR, hQ, top⟩ x rd
  set X := rd.double b x
  set w := b.cbrtExponent fine M |X| with hw
  set m := b.cbrtMag fine N M |X| with hm
  have y₀ := abs_nonneg w.1
  have Py : ((powYRel fine M : ℚ) : ℝ) * |w.1| ≤ 1.001 * (Q * |w.1|) := by rw [← mul_assoc]; gcongr
  have Qy : Q * |w.1| ≤ 1 / 2 ^ 20 * |w.1| := by gcongr
  have Qy₀ : 0 ≤ Q * |w.1| := by positivity
  have w₁ : |w.1| ≤ 20 := by
    have : |w.1| ≤ abs (log |X|) / 3 + |w.2| + abs (w.1 + w.2 - log |X| / 3) := by
      calc |w.1| = abs (log |X| / 3 - w.2 + (w.1 + w.2 - log |X| / 3)) := by congr 1; ring
        _ ≤ abs (log |X| / 3) + |w.2| + abs (w.1 + w.2 - log |X| / 3) := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = _ := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [hU] at lo₁; norm_num at ηs Qy ⊢; linarith
  have val : |m - exp (w.1 + w.2)| ≤ 1.162 * (R * m) + 4 * η ∧ 0 ≤ m ∧ exp (w.1 + w.2) ≤ 1.001 * m + 4 * η ∧ IsDouble m := by
    cases fine
    · have z : w.2 = 0 := by rw [hw]; unfold Machine.cbrtExponent; rw [ite_eq_right (by simp)]
      have hm' : m = b.expValue N w.1 := by rw [hm]; unfold Machine.cbrtMag; dsimp only; rw [ite_eq_right (by simp)]
      rw [ite_eq_right (by simp)] at hR
      obtain ⟨a₁, a₂, a₃⟩ := expValue_err b n₁ n₂ yd (w₁.trans (by norm_num))
      rw [← hm'] at a₁ a₂ a₃
      rw [z, add_zero]
      refine ⟨a₁.trans ?_, a₂, a₃, by rw [hm']; exact b.rnd_double _⟩
      have : ((expRel N : ℚ) : ℝ) * m ≤ 1.001 * R * m := by gcongr
      have : 0 ≤ R * m := by positivity
      linarith
    · have hm' : m = b.expValueLo N w.1 w.2 := by rw [hm]; unfold Machine.cbrtMag; dsimp only; rw [ite_eq_left rfl]
      rw [ite_eq_left rfl] at hR
      obtain ⟨a₁, a₂, a₃⟩ := expValueLo_err b n₁ n₂ (lo := w.2) yd (w₁.trans (by norm_num))
        (lo₁.trans (by rw [hU]; norm_num at ηs ⊢; linarith))
      rw [← hm'] at a₁ a₂ a₃
      refine ⟨a₁.trans ?_, a₂, a₃, by rw [hm']; exact b.rnd_double _⟩
      have : ((expRelLo N : ℚ) : ℝ) * m ≤ 1.001 * R * m := by gcongr
      have : 0 ≤ R * m := by positivity
      linarith
  obtain ⟨v₁, m₀, v₂, md⟩ := val
  set ρ := ((rd.rel : ℚ) : ℝ)
  have YT : abs (w.1 + w.2 - log |(x : ℝ)| / 3) ≤ 1.1813 * (Q * |w.1|) + 1.0012 * ρ + 1 / 2 ^ 100 := by
    calc _ = abs ((w.1 + w.2 - log |X| / 3) + (log |X| - log |(x : ℝ)|) / 3) := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith [ηs.trans (by norm_num : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 110)]
  have vm : |v| = m := by rw [vX]; split_ifs <;> simp [abs_of_nonneg m₀]
  -- the result is not small
  have m₃ : 1 / 2 ^ 70 ≤ m := by
    have l := log_two_lt_d9
    have : exp (-25) ≤ exp (w.1 + w.2) := exp_le_exp.2 (by
      have a := abs_le.1 w₁; have c := abs_le.1 (lo₁.trans (by rw [hU]; norm_num at ηs ⊢; linarith : _ ≤ (1 : ℝ)))
      linarith [a.1, c.1])
    have f : (2 : ℝ) ^ (-37 : ℤ) ≤ exp (-25) := by
      rw [← exp_int_mul_log_two]; exact exp_le_exp.2 (by push_cast; linarith [log_two_gt_d9])
    norm_num at f ηs ⊢; linarith
  -- and the bound
  obtain ⟨g₁, g₂⟩ := powBound_ge b (y := w.1) R₁ Q₀ m₀
  have whole : b.powBound R Q m w.1 ≤ B ∧ 0.999 * (b.powBound R Q m w.1 + ρ * m) ≤ B := by
    rw [BX]
    have B₀ : 0 ≤ b.powBound R Q m w.1 := le_trans (by positivity) g₁
    cases rd with
    | exact =>
      have : ρ = 0 := by change ((Reading.rel .exact : ℚ) : ℝ) = 0; simp [Reading.rel]
      rw [this, zero_mul, add_zero]
      exact ⟨le_rfl, by change _ ≤ b.powBound R Q m w.1; linarith⟩
    | index p q j =>
      have : ρ = 1 / 2 ^ 50 := by
        change ((Reading.rel (.index p q j) : ℚ) : ℝ) = _; rw [Reading.rel]; push_cast; rfl
      rw [this, ← vm]
      have := slopeBound_ge b (B := b.powBound R Q m w.1) (X := X) (v := v) (b.rnd_double _) B₀ (le_trans (by norm_num) X₁)
        (X₂.trans (by norm_num)) (by rw [vm]; exact m₃)
      rw [vm] at this ⊢
      exact this
  obtain ⟨g₃, g₄⟩ := whole
  have Rv : 0 ≤ R * m := by positivity
  have Qv : 0 ≤ Q * |w.1| * m := by positivity
  have Iv : 0 ≤ ρ * m := by positivity
  obtain ⟨z₁, z₂⟩ := pow_result' (B := B) m₀ v₁ v₂ R₁ Qy₀ r₀ YT (by norm_num at Qy r₁ ⊢; linarith) (by linarith)
  have Um : 0 ≤ U * m := mul_nonneg U_pos.le m₀
  have K : KernelResult m B (exp (log |(x : ℝ)| / 3)) :=
    ⟨md, g₁.trans g₃, by rw [abs_of_nonneg m₀]; linarith, z₂.trans (by linarith [le_trans (by positivity) (g₁.trans g₃)])⟩
  rw [← cbrt_exp xp] at K z₂
  by_cases neg : (x : ℝ) < 0
  · rw [ite_eq_left (sign.2 neg)] at vX
    rw [abs_of_neg neg, cbrt_neg] at K z₂
    have K' := K.neg
    rw [neg_neg, ← vX] at K'
    refine ⟨K', ?_⟩
    rw [vm, vX, show -m - cbrt x = -(m - -cbrt x) by ring, abs_neg]; linarith
  · rw [ite_eq_right (fun h => neg (sign.1 h))] at vX
    rw [abs_of_nonneg (not_lt.1 neg), ← vX] at K z₂
    refine ⟨K, ?_⟩
    rw [vm]; linarith

end Libq
