module

public import Libq.AsinDD

/-!
# The lean double-double kernel of asin and acos

`lean::arc_value` (include/q/math/detail/dd.hpp) within its bound. The input is a reading's double-double, which is
near 1 only as a value next to its high part (`DD.Ones`): with |x.hi| < 1 it stays U/2 below 1.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The input and its root -/

/-- |x| as `a`: at most 1, and 1 exactly or U/2 below it. -/
theorem arcAbs_facts {a : DD ℝ} (o : a.Ok) (n : a.Ones) (h₀ : 0 ≤ a.hi) (h₁ : a.hi < 1 ∨ (a.hi = 1 ∧ a.lo = 0)) :
    0 ≤ a.val ∧ a.val ≤ 1 ∧ ((a.hi = 1 ∧ a.lo = 0) ∨ 0.49 * U ≤ 1 - a.val) := by
  have hU := U_val; have U₀ := U_pos
  have v₀ := DD.val_nonneg o h₀
  have sm := o.small
  rw [abs_of_nonneg h₀] at sm
  have e : a.val = a.hi + a.lo := rfl
  have l₁ := (abs_le.1 sm).2
  have l₂ := le_abs_self a.lo
  have l₃ := neg_abs_le a.lo
  rcases h₁ with h | ⟨h, l⟩
  · have key : a.val ≤ 1 ∧ 0.49 * U ≤ 1 - a.val := by
      rcases le_total a.hi (1 / 2) with h' | h'
      · have : U * a.hi ≤ U * (1 / 2) := mul_le_mul_of_nonneg_left h' U₀.le
        rw [hU] at *; constructor <;> linarith
      · have b₁ := o.hi.below_one h
        have n₁ := n.1
        rcases le_total a.val 1 with c | c
        · rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 - a.val by linarith)] at n₁
          constructor <;> linarith
        · rw [abs_of_nonpos (show 1 - a.val ≤ 0 by linarith)] at n₁
          exfalso; linarith
    exact ⟨v₀, key.1, .inr key.2⟩
  · exact ⟨v₀, by rw [e, h, l]; norm_num, .inl ⟨h, l⟩⟩

/-- The root's argument `1 − a²` as the code forms it, before the root. -/
noncomputable def arcSquare (b : Build) (a : DD ℝ) : DD ℝ :=
  let p := b.twoProd a.hi a.hi
  let h := b.fastTwoSum 1 (-p.hi)
  b.twoSum h.hi (b.rnd (h.lo - b.rnd (p.lo + b.prod 94 (2 * a.hi) a.lo)))

set_option maxHeartbeats 1000000 in
/-- `1 − a²` within 10.1·U², and within 6.1·U² where a.hi² rounds to at least 1/2 (then 1 − p is exact). -/
theorem arcSquare_err (b : Build) {a : DD ℝ} (o : a.Ok) (h₀ : 0 ≤ a.hi) (h₁ : a.hi ≤ 1) :
    (arcSquare b a).Ok ∧ |(arcSquare b a).val - (1 - a.val ^ 2)| ≤ 10.1 * (U * U)
      ∧ (1 / 2 ≤ a.hi ^ 2 → |(arcSquare b a).val - (1 - a.val ^ 2)| ≤ 6.1 * (U * U)) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  have UU : U * U = 1 / 2 ^ 106 := UU_val
  have sm := o.small
  rw [abs_of_nonneg h₀] at sm
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  unfold arcSquare
  dsimp only
  obtain ⟨pd₁, pd₂, pv, ph, pl⟩ := b.twoProd_spec o.hi o.hi
  set p := b.twoProd a.hi a.hi
  have aa : a.hi * a.hi ≤ 1 := by nlinarith
  have aa₀ : 0 ≤ a.hi * a.hi := by positivity
  rw [abs_of_nonneg aa₀] at ph pl
  have p₁ : p.hi ≤ 1 := by
    have : p.hi = b.rnd (a.hi * a.hi) := rfl
    rw [this, ← b.rnd_eq one]; exact b.rnd_mono aa
  have p₀ : 0 ≤ p.hi := by
    have : p.hi = b.rnd (a.hi * a.hi) := rfl
    rw [this]; exact b.rnd_nonneg aa₀
  obtain ⟨hO, hv, hh⟩ := b.fastTwoSum_spec one pd₁.neg (.inl (by rw [abs_neg, abs_one, abs_of_nonneg p₀]; exact p₁))
  set h := b.fastTwoSum 1 (-p.hi)
  have hsm := hO.small
  have hh₁ : |h.hi| ≤ 1 := by
    have e₁ : h.hi = b.rnd (1 - p.hi) := by rw [hh]; ring_nf
    have l : 0 ≤ h.hi := by rw [e₁]; exact b.rnd_nonneg (by linarith)
    have r : h.hi ≤ 1 := by
      calc h.hi = b.rnd (1 - p.hi) := e₁
        _ ≤ b.rnd 1 := b.rnd_mono (by linarith)
        _ = 1 := b.rnd_eq one
    rw [abs_of_nonneg l]; exact r
  have hl₁ : |h.lo| ≤ U := hsm.trans (by have := mul_le_mul_of_nonneg_left hh₁ U₀.le; linarith)
  -- the products of the low parts
  have al : |2 * a.hi * a.lo| ≤ 2 * U := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2), abs_of_nonneg h₀]
    have : a.hi * |a.lo| ≤ 1 * (U * 1) := mul_le_mul h₁ (sm.trans (by nlinarith)) (abs_nonneg _) zero_le_one
    linarith
  have Pe := b.prod_err 94 (2 * a.hi) a.lo
  set P := b.prod 94 (2 * a.hi) a.lo
  have Pe' : |P - 2 * a.hi * a.lo| ≤ 2.0001 * (U * U) := by
    have : U * |2 * a.hi * a.lo| ≤ U * (2 * U) := by gcongr
    linarith
  have pl' : |p.lo| ≤ U + 2 * η := by
    have : U * (a.hi * a.hi) ≤ U * 1 := by gcongr
    linarith
  have pP : |p.lo + P| ≤ 3.0001 * U := by
    have := abs_add_le p.lo P
    have : |P| ≤ |2 * a.hi * a.lo| + |P - 2 * a.hi * a.lo| := by
      calc |P| = |2 * a.hi * a.lo + (P - 2 * a.hi * a.lo)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at *; linarith
  have ce := b.rnd_err (p.lo + P)
  set c := b.rnd (p.lo + P)
  have ce' : |c - (p.lo + P)| ≤ 3.0002 * (U * U) := by
    have : U * |p.lo + P| ≤ U * (3.0001 * U) := by gcongr
    linarith
  have c₁ : |c| ≤ 3.0002 * U := by
    have : |c| ≤ |p.lo + P| + |c - (p.lo + P)| := by
      calc |c| = |(p.lo + P) + (c - (p.lo + P))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at *; linarith
  have ee := b.rnd_err (h.lo - c)
  set e := b.rnd (h.lo - c)
  have ee' : |e - (h.lo - c)| ≤ 4.0003 * (U * U) := by
    have : |h.lo - c| ≤ 4.0002 * U := by have := abs_sub h.lo c; linarith
    have : U * |h.lo - c| ≤ U * (4.0002 * U) := by gcongr
    linarith
  obtain ⟨σO, σv, -⟩ := b.twoSum_spec hO.hi (b.rnd_double (h.lo - c))
  refine ⟨σO, ?_, fun big => ?_⟩
  all_goals rw [σv]
  · have id : h.hi + e - (1 - a.val ^ 2) = (e - (h.lo - c)) - (c - (p.lo + P)) - (P - 2 * a.hi * a.lo)
        + (a.hi * a.hi - p.val) + a.lo ^ 2 := by
      have hv' : h.hi + h.lo = 1 + -p.hi := hv
      unfold DD.val at *; linear_combination hv'
    rw [id]
    have lo2 : a.lo ^ 2 ≤ U * U := by
      have : |a.lo| ≤ U := sm.trans (by nlinarith)
      nlinarith [sq_abs a.lo, abs_nonneg a.lo]
    have := abs_sub_comm (a.hi * a.hi) p.val
    calc _ ≤ |e - (h.lo - c)| + |c - (p.lo + P)| + |P - 2 * a.hi * a.lo| + |a.hi * a.hi - p.val| + |a.lo ^ 2| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
            (add_le_add ((abs_sub _ _).trans le_rfl) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg a.lo)]; linarith
  · -- 1 − p is exact, so h.lo = 0 and e = −c
    have pb : 1 / 2 ≤ p.hi := by
      have : p.hi = b.rnd (a.hi * a.hi) := rfl
      rw [this, ← b.rnd_eq (show IsDouble ((1 : ℝ) / 2) from by
        simpa using isDouble_zpow (e := -1) (by norm_num))]
      exact b.rnd_mono (by nlinarith)
    have d : IsDouble (1 - p.hi) := one.sub_of_le pd₁ (by rw [abs_one, abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith), abs_of_nonneg p₀]; linarith)
    have hhi : h.hi = 1 - p.hi := by rw [hh, show (1 : ℝ) + -p.hi = 1 - p.hi by ring, b.rnd_eq d]
    have hlo : h.lo = 0 := by
      have hv' : h.hi + h.lo = 1 + -p.hi := hv
      linarith
    have he : e = -c := by
      change b.rnd (h.lo - c) = -c
      rw [hlo, zero_sub, b.rnd_neg, b.rnd_eq (b.rnd_double _)]
    have id : h.hi + e - (1 - a.val ^ 2) = -(c - (p.lo + P)) - (P - 2 * a.hi * a.lo)
        + (a.hi * a.hi - p.val) + a.lo ^ 2 := by
      rw [he, hhi]; unfold DD.val; ring
    rw [id]
    have lo2 : a.lo ^ 2 ≤ U * U := by
      have : |a.lo| ≤ U := sm.trans (by nlinarith)
      nlinarith [sq_abs a.lo, abs_nonneg a.lo]
    have := abs_sub_comm (a.hi * a.hi) p.val
    calc _ ≤ |c - (p.lo + P)| + |P - 2 * a.hi * a.lo| + |a.hi * a.hi - p.val| + |a.lo ^ 2| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
            (add_le_add (by rw [abs_neg]) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg a.lo)]; linarith

/-- A root's move: |√s − √q| ≤ |s − q|/√q. -/
theorem sqrt_move {s q : ℝ} (s₀ : 0 ≤ s) (q₀ : 0 < q) : |√s - √q| ≤ |s - q| / √q := by
  have Q : 0 < √q := sqrt_pos.2 q₀
  have S : 0 ≤ √s := sqrt_nonneg s
  have e : (√s - √q) * (√s + √q) = s - q := by nlinarith [sq_sqrt s₀, sq_sqrt q₀.le]
  rw [le_div_iff₀ Q]
  calc |√s - √q| * √q ≤ |√s - √q| * (√s + √q) := by gcongr; linarith
    _ = |s - q| := by rw [← e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √s + √q)]

set_option maxHeartbeats 1000000 in
/-- **The root w = √(1 − a²)** within 2^-75: past a.hi² ≥ 1/2 the square is within 6.1·U² and 1 − a² ≥ 0.49·U. -/
theorem arcRoot_err (b : Build) {a : DD ℝ} (o : a.Ok) (n : a.Ones) (h₀ : 0 ≤ a.hi) (h₁ : a.hi < 1 ∨ (a.hi = 1 ∧ a.lo = 0)) :
    (b.ddSqrt (arcSquare b a)).Ok ∧ 0 ≤ (b.ddSqrt (arcSquare b a)).hi
      ∧ |(b.ddSqrt (arcSquare b a)).val - √(1 - a.val ^ 2)| ≤ 1 / 2 ^ 75 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have UU : U * U = 1 / 2 ^ 106 := UU_val
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  obtain ⟨v₀, v₁, ex | far⟩ := arcAbs_facts o n h₀ h₁
  · -- 1 exactly: the square is 0, and so is its root
    obtain ⟨hh, hl⟩ := ex
    have z : (arcSquare b a).hi = 0 := by
      unfold arcSquare Machine.twoSum Machine.fastTwoSum Machine.twoProd Machine.prod
      simp only [hh, hl, mul_one, mul_zero, sub_self, b.rnd_eq one, b.rnd_zero, add_zero, zero_add,
        ite_self, add_neg_cancel, sub_zero]
      rw [zero_sub, b.rnd_neg, b.rnd_eq one, sub_neg_eq_add, neg_add_cancel, b.rnd_zero, b.rnd_zero, b.rnd_zero]
    rw [ddSqrt_zero b z, show a.val = 1 by unfold DD.val; rw [hh, hl]; norm_num]
    refine ⟨DD.Ok.of isDouble_zero, le_rfl, ?_⟩
    simp [DD.val]
  · have ha₁ : a.hi ≤ 1 := by rcases h₁ with h | h <;> [linarith; linarith [h.1]]
    obtain ⟨σO, e₁, e₂⟩ := arcSquare_err b o h₀ ha₁
    set σ := arcSquare b a
    set Q := 1 - a.val ^ 2 with hQ
    have Q₀ : 0.49 * U ≤ Q := by rw [hQ]; nlinarith
    have σv : 0.489 * U ≤ σ.val := by have := (abs_le.1 e₁).1; rw [hU] at *; linarith
    have σh : 2 ^ (-600 : ℤ) ≤ σ.hi := by
      have sm := σO.small
      have hv := σO.val_le
      have hp : 0 < σ.hi := by
        by_contra c; push Not at c
        rw [abs_of_nonpos c] at sm
        have := le_abs_self σ.lo
        unfold DD.val at σv; rw [hU] at *; linarith
      rw [abs_of_pos hp, abs_of_nonneg (by linarith)] at hv
      have z₁ : (2 : ℝ) ^ (-600 : ℤ) ≤ 2 ^ (-55 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have z₂ : (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 := by norm_num
      rw [z₂] at z₁; rw [hU] at *; nlinarith
    obtain ⟨wO, wp, we, wh⟩ := ddSqrt_err b σO σh
    set w := b.ddSqrt σ
    refine ⟨wO, wp.le, ?_⟩
    have σ₁ : σ.val ≤ 1.0001 := by have := (abs_le.1 e₁).2; rw [hU] at *; nlinarith
    have wh₁ : w.hi ≤ 1.001 := by
      have l := (abs_le.1 wO.small).1
      rw [abs_of_pos wp] at l
      have m₁ := (abs_le.1 we).2
      have : √σ.val ≤ 1.0001 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
      have ev : w.val = w.hi + w.lo := rfl
      have k : w.hi * (1 - U - 5.3 * (U * U)) ≤ 1.0001 := by
        have : w.hi * (1 - U - 5.3 * (U * U)) = w.hi - U * w.hi - 5.3 * (U * U) * w.hi := by ring
        rw [this]; linarith
      rw [UU, hU] at k; nlinarith
    have mv := sqrt_move (by linarith : 0 ≤ σ.val) (by linarith : 0 < Q)
    have w₁ : |w.val - √σ.val| ≤ 5.3 * (U * U) * 1.001 := we.trans (by gcongr)
    have tot : |w.val - √Q| ≤ 5.3 * (U * U) * 1.001 + |σ.val - Q| / √Q := by
      calc |w.val - √Q| = |(w.val - √σ.val) + (√σ.val - √Q)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add w₁ mv
    refine tot.trans ?_
    by_cases big : 1 / 2 ≤ a.hi ^ 2
    · have q₁ : 7.3e-9 ≤ √Q := le_sqrt_of_sq_le (by rw [hU] at Q₀; linarith)
      have : |σ.val - Q| / √Q ≤ 6.1 * (U * U) / 7.3e-9 :=
        (div_le_div_of_nonneg_right (e₂ big) (sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) q₁)
      rw [UU] at this ⊢; norm_num at this ⊢; linarith
    · push Not at big
      have hv := o.hi_near
      have Aa : a.val ≤ a.hi * (1 + 1.002 * U) := by
        rw [abs_of_nonneg v₀] at hv; have := (abs_le.1 hv).1; rw [hU] at *; nlinarith
      have Q₂ : 0.49 ≤ Q := by
        rw [hQ]
        have : a.val ^ 2 ≤ (a.hi * (1 + 1.002 * U)) ^ 2 := by gcongr
        rw [hU] at this; nlinarith
      have q₁ : 0.7 ≤ √Q := le_sqrt_of_sq_le (by linarith)
      have : |σ.val - Q| / √Q ≤ 10.1 * (U * U) / 0.7 :=
        (div_le_div_of_nonneg_right e₁ (sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) q₁)
      rw [UU] at this ⊢; norm_num at this ⊢; linarith

/-! ## The step -/

/-- arcsin moves by at most 1/0.7 of its argument's move on [0, 0.7072]. -/
theorem arcsin_lip {x y : ℝ} (x₀ : 0 ≤ x) (y₀ : 0 ≤ y) (x₁ : x ≤ 0.7072) (y₁ : y ≤ 0.7072) :
    |arcsin x - arcsin y| ≤ |x - y| / 0.7 := by
  have k : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 0.7072 → arcsin v - arcsin u ≤ (v - u) / 0.7 := fun u v u₀ uv v₁ => by
    refine (arcsin_sub_le_of_le u₀ uv (by linarith)).trans ?_
    have : 0.7 ≤ √((1 - v) * (1 + v)) := le_sqrt_of_sq_le (by nlinarith)
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) this
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 (arcsin_le_arcsin h)), abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub, neg_sub]
    exact k x y x₀ h y₁
  · rw [abs_of_nonneg (sub_nonneg.2 (arcsin_le_arcsin h)), abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact k y x y₀ h x₁

/-- The step's index and angle: j ≤ 64 and jπ/128 within 0.017101 of asin a. -/
noncomputable def arcStep (b : Build) (a w : DD ℝ) : ℕ :=
  let high := w.hi < a.hi
  let k := asinStep.getD ⌊b.rnd ((if high then w.hi else a.hi) * 128 + 1 / 2)⌋₊ 0
  if high then 64 - k else k

set_option maxHeartbeats 1000000 in
theorem arcStep_angle (b : Build) {a w : DD ℝ} (o : a.Ok) (h₀ : 0 ≤ a.hi) (A₀ : 0 ≤ a.val) (A₁ : a.val ≤ 1)
    (wO : w.Ok) (w₀ : 0 ≤ w.hi) (we : |w.val - √(1 - a.val ^ 2)| ≤ 1 / 2 ^ 75) :
    arcStep b a w ≤ 64 ∧ |arcsin a.val - arcStep b a w * (π / 128)| ≤ 0.017101 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have hη' := Build.η_le_U
  set A := a.val
  set W := √(1 - A ^ 2) with hW
  have W₀ : 0 ≤ W := sqrt_nonneg _
  have WW : W ^ 2 = 1 - A ^ 2 := sq_sqrt (by nlinarith)
  have ha := o.hi_near
  rw [abs_of_nonneg A₀] at ha
  have hw := wO.hi_near
  have wv : |w.val| ≤ W + 1 / 2 ^ 75 := by
    have := abs_sub_abs_le_abs_sub w.val W; rw [abs_of_nonneg W₀] at this; linarith
  have hw' : |w.hi - W| ≤ 1.001 * U * W + 1 / 2 ^ 74 := by
    have : |w.hi - W| ≤ |w.hi - w.val| + |w.val - W| := by
      calc |w.hi - W| = |(w.hi - w.val) + (w.val - W)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have : 1.001 * U * |w.val| ≤ 1.001 * U * (W + 1 / 2 ^ 75) := by gcongr
    rw [hU] at *; norm_num at *; linarith
  unfold arcStep
  dsimp only
  set m := if w.hi < a.hi then w.hi else a.hi with hm
  have m₀ : 0 ≤ m := by rw [hm]; split_ifs <;> assumption
  have ma : m ≤ a.hi := by rw [hm]; split_ifs with h; exacts [h.le, le_rfl]
  have mw : m ≤ w.hi := by rw [hm]; split_ifs with h; exacts [le_rfl, not_lt.1 h]
  -- m ≤ √½ and a hair
  have m₁ : m ≤ 0.70711 := by
    have AW : 2 * (A * W) ≤ 1 := by nlinarith [sq_nonneg (A - W)]
    have a₁ : a.hi ≤ A * (1 + 1.001 * U) := by have := (abs_le.1 ha).2; nlinarith
    have w₁ : w.hi ≤ W * (1 + 1.001 * U) + 1 / 2 ^ 74 := by have := (abs_le.1 hw').2; nlinarith
    have mm : m * m ≤ a.hi * w.hi := mul_le_mul ma mw m₀ (by linarith)
    have A₂ : A * (1 + 1.001 * U) ≤ 1.001 := by rw [hU]; nlinarith
    have k : a.hi * w.hi ≤ A * (1 + 1.001 * U) * (W * (1 + 1.001 * U) + 1 / 2 ^ 74) :=
      mul_le_mul a₁ w₁ w₀ (by positivity)
    have k₂ : A * (1 + 1.001 * U) * (W * (1 + 1.001 * U) + 1 / 2 ^ 74)
        = (A * W) * (1 + 1.001 * U) ^ 2 + A * (1 + 1.001 * U) * (1 / 2 ^ 74) := by ring
    have k₃ : (A * W) * (1 + 1.001 * U) ^ 2 ≤ 1 / 2 * (1 + 1.001 * U) ^ 2 := by gcongr; linarith
    have k₄ : A * (1 + 1.001 * U) * (1 / 2 ^ 74) ≤ 1.001 * (1 / 2 ^ 74) := by gcongr
    have : m * m ≤ 0.50000001 := by rw [hU] at k₃; norm_num at k₃ k₄; nlinarith
    nlinarith
  -- the index
  have re := b.rnd_err (m * 128 + 1 / 2)
  set r := b.rnd (m * 128 + 1 / 2)
  rw [abs_of_nonneg (show 0 ≤ m * 128 + 1 / 2 by linarith)] at re
  have r₀ : 0 ≤ r := b.rnd_nonneg (by linarith)
  set k := ⌊r⌋₊ with hk
  have f₁ : (k : ℝ) ≤ r := Nat.floor_le r₀
  have f₂ : r < k + 1 := Nat.lt_floor_add_one r
  have rU : U * (m * 128 + 1 / 2) ≤ U * 92 := mul_le_mul_of_nonneg_left (by linarith) U₀.le
  have k₁ : k < 92 := by
    have : (k : ℝ) < 92 := by rw [hU] at *; linarith [(abs_le.1 re).2]
    exact_mod_cast this
  have sl : ((stepLow k : ℚ) : ℝ) ≤ m := by
    have e : ((stepLow k : ℚ) : ℝ) = ((k : ℝ) - 1 / 2) / 128 - 1 / 2 ^ 50 := by unfold stepLow; push_cast; ring
    rw [e]; have := (abs_le.1 re).2; rw [hU] at *; linarith
  have sh : m ≤ ((stepHigh k : ℚ) : ℝ) := by
    have e : ((stepHigh k : ℚ) : ℝ) = min (((k : ℝ) + 1 / 2) / 128 + 1 / 2 ^ 50) (70711 / 100000) := by
      unfold stepHigh; push_cast; ring_nf
    rw [e, le_min_iff]
    have := (abs_le.1 re).1; rw [hU] at *
    constructor <;> linarith
  obtain ⟨st, st₁⟩ := step_angle k₁ sl sh
  set j₀ := asinStep.getD k 0
  have j₀' : (j₀ : ℝ) ≤ 32 := by exact_mod_cast st₁
  have tiny : ∀ z : ℝ, 0 ≤ z → z ≤ 0.70712 → |z - m| ≤ 2.2 * U + 1 / 2 ^ 74 →
      |arcsin z - arcsin m| ≤ 1e-14 := fun z z₀ z₁ zm => by
    refine (arcsin_lip z₀ m₀ (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by norm_num)]; rw [hU] at zm; norm_num at zm ⊢; linarith
  by_cases hh : w.hi < a.hi
  · rw [ite_eq_left hh] at hm ⊢
    rw [hm] at m₀ m₁ ma mw st sl sh
    -- θ = π/2 − j₀π/128, and asin W = π/2 − asin A
    have aW : arcsin W = π / 2 - arcsin A := by
      rw [hW, ← arccos_eq_arcsin A₀, arccos_eq_pi_div_two_sub_arcsin]
    have W₁ : W ≤ 0.70712 := by
      have h1 := (abs_le.1 hw').1
      have Wl : W ≤ 1 := by nlinarith
      have : 1.001 * U * W ≤ 1.001 * U * 1 := by gcongr
      rw [hU] at *; norm_num at h1 this ⊢; linarith
    have t := tiny W W₀ W₁ (by
      rw [hm, abs_sub_comm]
      have Wl : W ≤ 1 := by nlinarith
      have : 1.001 * U * W ≤ 1.001 * U * 1 := by gcongr
      linarith)
    rw [hm] at t
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]
    calc |arcsin A - ((64 : ℕ) - (j₀ : ℝ)) * (π / 128)|
        = |-((arcsin W - arcsin w.hi) + (arcsin w.hi - j₀ * (π / 128)))| := by rw [aW]; congr 1; push_cast; ring
      _ ≤ _ := by rw [abs_neg]; exact (abs_add_le _ _).trans (by linarith)
  · rw [ite_eq_right hh] at hm ⊢
    rw [hm] at m₀ m₁ ma mw st sl sh
    have A₂ : A ≤ 0.70712 := by have := (abs_le.1 ha).1; rw [hU] at *; nlinarith
    have t := tiny A A₀ A₂ (by
      rw [hm, abs_sub_comm]; have : 1.001 * U * A ≤ 1.001 * U * 1 := by gcongr
      linarith)
    rw [hm] at t
    refine ⟨by omega, ?_⟩
    calc |arcsin A - j₀ * (π / 128)| = |(arcsin A - arcsin a.hi) + (arcsin a.hi - j₀ * (π / 128))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-! ## d = a·cos θ − w·sin θ -/

theorem rnd_bound (b : Build) {x X : ℝ} (h : |x| ≤ X) : |b.rnd x - x| ≤ U * X + η ∧ |b.rnd x| ≤ (1 + U) * X + η := by
  have e := b.rnd_err x
  have : U * |x| ≤ U * X := mul_le_mul_of_nonneg_left h U_pos.le
  refine ⟨by linarith, ?_⟩
  have := abs_sub_abs_le_abs_sub (b.rnd x) x
  nlinarith

/-- The low part of d as the code adds it. -/
noncomputable def arcDl (b : Build) (a w s c : DD ℝ) : ℝ :=
  let p1 := b.twoProd a.hi c.hi
  let p2 := b.twoProd w.hi s.hi
  let d := b.twoSum p1.hi (-p2.hi)
  b.rnd (b.rnd (d.lo + b.rnd (p1.lo - p2.lo)) + b.rnd (b.rnd (a.hi * c.lo + b.rnd (a.lo * c.hi))
    - b.rnd (w.hi * s.lo + b.rnd (w.lo * s.hi))))

set_option maxHeartbeats 2000000 in
/-- **d + dl** against a·c − w·s for the table's c ≈ cos θ and s ≈ sin θ: within 23.1·U², with |dl| ≤ 7U. -/
theorem arcD_err (b : Build) {a w s c : DD ℝ} (o : a.Ok) (h₀ : 0 ≤ a.hi) (ha₁ : a.hi ≤ 1) (wO : w.Ok)
    (w₀ : 0 ≤ w.hi) (w₁ : w.hi ≤ 1.001) (sO : s.Ok) (cO : c.Ok) (s₁ : |s.hi| ≤ 1.0001) (c₁ : |c.hi| ≤ 1.0001)
    (hT : |a.val * c.val - w.val * s.val| ≤ 0.0172) :
    IsDouble (b.twoSum (b.twoProd a.hi c.hi).hi (-(b.twoProd w.hi s.hi).hi)).hi ∧ IsDouble (arcDl b a w s c)
      ∧ |arcDl b a w s c| ≤ 7 * U ∧ |(b.twoSum (b.twoProd a.hi c.hi).hi (-(b.twoProd w.hi s.hi).hi)).hi| ≤ 0.0173
      ∧ |(b.twoSum (b.twoProd a.hi c.hi).hi (-(b.twoProd w.hi s.hi).hi)).hi + arcDl b a w s c
          - (a.val * c.val - w.val * s.val)| ≤ 23.1 * (U * U) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  have UU : U * U = 1 / 2 ^ 106 := UU_val
  have u₁ : U ≤ 1e-15 := by rw [hU]; norm_num
  obtain ⟨q₁, q₂, qv, qh, ql⟩ := b.twoProd_spec o.hi cO.hi
  obtain ⟨r₁, r₂, rv, rh, rl⟩ := b.twoProd_spec wO.hi sO.hi
  set p1 := b.twoProd a.hi c.hi
  set p2 := b.twoProd w.hi s.hi
  obtain ⟨dO, dv, -⟩ := b.twoSum_spec q₁ r₁.neg
  set d := b.twoSum p1.hi (-p2.hi)
  -- magnitudes
  have al : |a.lo| ≤ U := o.small.trans (by rw [abs_of_nonneg h₀]; nlinarith)
  have wl : |w.lo| ≤ 1.001 * U := wO.small.trans (by rw [abs_of_nonneg w₀]; nlinarith)
  have sl : |s.lo| ≤ 1.0001 * U := sO.small.trans (by nlinarith [abs_nonneg s.hi])
  have cl : |c.lo| ≤ 1.0001 * U := cO.small.trans (by nlinarith [abs_nonneg c.hi])
  have ac : |a.hi * c.hi| ≤ 1.0001 := by rw [abs_mul, abs_of_nonneg h₀]; nlinarith [abs_nonneg c.hi]
  have ws : |w.hi * s.hi| ≤ 1.0012 := by rw [abs_mul, abs_of_nonneg w₀]; nlinarith [abs_nonneg s.hi]
  have q₃ : |p1.lo| ≤ 1.0001 * U + 2 * η := by have := mul_le_mul_of_nonneg_left ac U₀.le; linarith
  have r₃ : |p2.lo| ≤ 1.0012 * U + 2 * η := by have := mul_le_mul_of_nonneg_left ws U₀.le; linarith
  -- the cross terms
  have x₁ : |a.lo * c.hi| ≤ 1.0001 * U := by rw [abs_mul]; nlinarith [abs_nonneg a.lo, abs_nonneg c.hi]
  have x₂ : |w.lo * s.hi| ≤ 1.0012 * U := by rw [abs_mul]; nlinarith [abs_nonneg w.lo, abs_nonneg s.hi]
  have x₃ : |a.hi * c.lo| ≤ 1.0001 * U := by rw [abs_mul, abs_of_nonneg h₀]; nlinarith [abs_nonneg c.lo]
  have x₄ : |w.hi * s.lo| ≤ 1.0012 * U := by rw [abs_mul, abs_of_nonneg w₀]; nlinarith [abs_nonneg s.lo]
  have x₅ : |a.lo * c.lo| ≤ 1.0001 * (U * U) := by rw [abs_mul]; nlinarith [abs_nonneg a.lo, abs_nonneg c.lo]
  have x₆ : |w.lo * s.lo| ≤ 1.0012 * (U * U) := by rw [abs_mul]; nlinarith [abs_nonneg w.lo, abs_nonneg s.lo]
  -- the exact sum before the roundings
  have T_eq : a.val * c.val - w.val * s.val = (d.hi + d.lo) + (p1.lo - p2.lo) + (a.hi * c.lo + a.lo * c.hi)
      - (w.hi * s.lo + w.lo * s.hi) + (a.lo * c.lo - w.lo * s.lo) + ((a.hi * c.hi - p1.val) - (w.hi * s.hi - p2.val)) := by
    have : d.hi + d.lo = p1.hi + -p2.hi := dv
    unfold DD.val at *; linear_combination -this
  -- d.hi is small, and so d.lo
  have dsum : |d.hi + d.lo| ≤ 0.01721 := by
    have : |d.hi + d.lo| ≤ |a.val * c.val - w.val * s.val| + |p1.lo - p2.lo| + |a.hi * c.lo + a.lo * c.hi|
        + |w.hi * s.lo + w.lo * s.hi| + |a.lo * c.lo - w.lo * s.lo| + |a.hi * c.hi - p1.val| + |w.hi * s.hi - p2.val| := by
      have e : d.hi + d.lo = (a.val * c.val - w.val * s.val) - (p1.lo - p2.lo) - (a.hi * c.lo + a.lo * c.hi)
          + (w.hi * s.lo + w.lo * s.hi) - (a.lo * c.lo - w.lo * s.lo) - (a.hi * c.hi - p1.val) + (w.hi * s.hi - p2.val) := by
        linear_combination -T_eq
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans le_rfl) le_rfl))
        le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have := abs_sub p1.lo p2.lo; have := abs_add_le (a.hi * c.lo) (a.lo * c.hi)
    have := abs_add_le (w.hi * s.lo) (w.lo * s.hi); have := abs_sub (a.lo * c.lo) (w.lo * s.lo)
    rw [abs_sub_comm] at qv rv
    linarith
  have dh : |d.hi| ≤ 0.0173 := by
    have := dO.small; have := abs_add_le d.hi d.lo
    have k : |d.hi| ≤ |d.hi + d.lo| + |d.lo| := by
      calc |d.hi| = |(d.hi + d.lo) - d.lo| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have : U * |d.hi| ≤ 1e-15 * |d.hi| := by gcongr
    nlinarith [abs_nonneg d.hi]
  have dl₁ : |d.lo| ≤ 0.0173 * U := dO.small.trans (by nlinarith)
  -- the eight roundings
  obtain ⟨e₁, m₁⟩ := rnd_bound b (x := p1.lo - p2.lo) (X := 2.0014 * U) (by
    have := abs_sub p1.lo p2.lo; linarith)
  set y₁ := b.rnd (p1.lo - p2.lo)
  obtain ⟨e₂, m₂⟩ := rnd_bound b (x := d.lo + y₁) (X := 2.02 * U) (by
    have := abs_add_le d.lo y₁; nlinarith)
  set y₂ := b.rnd (d.lo + y₁)
  obtain ⟨e₃, m₃⟩ := rnd_bound b x₁
  set y₃ := b.rnd (a.lo * c.hi)
  obtain ⟨e₄, m₄⟩ := rnd_bound b (x := a.hi * c.lo + y₃) (X := 2.0003 * U) (by
    have := abs_add_le (a.hi * c.lo) y₃; nlinarith)
  set y₄ := b.rnd (a.hi * c.lo + y₃)
  obtain ⟨e₅, m₅⟩ := rnd_bound b x₂
  set y₅ := b.rnd (w.lo * s.hi)
  obtain ⟨e₆, m₆⟩ := rnd_bound b (x := w.hi * s.lo + y₅) (X := 2.0025 * U) (by
    have := abs_add_le (w.hi * s.lo) y₅; nlinarith)
  set y₆ := b.rnd (w.hi * s.lo + y₅)
  obtain ⟨e₇, m₇⟩ := rnd_bound b (x := y₄ - y₆) (X := 4.003 * U) (by
    have := abs_sub y₄ y₆; nlinarith)
  set y₇ := b.rnd (y₄ - y₆)
  obtain ⟨e₈, m₈⟩ := rnd_bound b (x := y₂ + y₇) (X := 6.03 * U) (by
    have := abs_add_le y₂ y₇; nlinarith)
  have dle : arcDl b a w s c = b.rnd (y₂ + y₇) := rfl
  refine ⟨dO.hi, b.rnd_double _, by rw [dle]; nlinarith, dh, ?_⟩
  rw [dle, T_eq]
  have e : d.hi + b.rnd (y₂ + y₇) - ((d.hi + d.lo) + (p1.lo - p2.lo) + (a.hi * c.lo + a.lo * c.hi)
      - (w.hi * s.lo + w.lo * s.hi) + (a.lo * c.lo - w.lo * s.lo) + ((a.hi * c.hi - p1.val) - (w.hi * s.hi - p2.val)))
      = (b.rnd (y₂ + y₇) - (y₂ + y₇)) + (y₂ - (d.lo + y₁)) + (y₁ - (p1.lo - p2.lo)) + (y₇ - (y₄ - y₆))
        + (y₄ - (a.hi * c.lo + y₃)) + (y₃ - a.lo * c.hi) - (y₆ - (w.hi * s.lo + y₅)) - (y₅ - w.lo * s.hi)
        - (a.lo * c.lo - w.lo * s.lo) - ((a.hi * c.hi - p1.val) - (w.hi * s.hi - p2.val)) := by ring
  rw [e]
  have := abs_sub (a.lo * c.lo) (w.lo * s.lo)
  have := abs_sub (a.hi * c.hi - p1.val) (w.hi * s.hi - p2.val)
  rw [abs_sub_comm (a.hi * c.hi), abs_sub_comm (w.hi * s.hi)] at this
  have tri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇ - x₈ - x₉ - x₁₀|
      ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| + |x₉| + |x₁₀| := fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ => by
    have h₁ := abs_add_le x₁ x₂; have h₂ := abs_add_le (x₁ + x₂) x₃; have h₃ := abs_add_le (x₁ + x₂ + x₃) x₄
    have h₄ := abs_add_le (x₁ + x₂ + x₃ + x₄) x₅; have h₅ := abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆
    have h₆ := abs_sub (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) x₇; have h₇ := abs_sub (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇) x₈
    have h₈ := abs_sub (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇ - x₈) x₉
    have h₉ := abs_sub (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇ - x₈ - x₉) x₁₀
    linarith
  refine (tri _ _ _ _ _ _ _ _ _ _).trans ?_
  have : U * (6.03 * U) + U * (2.02 * U) + U * (2.0014 * U) + U * (4.003 * U) + U * (2.0003 * U) + U * (1.0001 * U)
      + U * (2.0025 * U) + U * (1.0012 * U) = 20.0585 * (U * U) := by ring
  linarith

end Libq
