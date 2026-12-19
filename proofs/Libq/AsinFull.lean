module

public import Libq.AsinLean

/-!
# The full double-double kernel of asin and acos

`full::arc_value` (include/q/math/detail/dd.hpp): atan2 of x and the cofactor w = √((1 − x)(1 + x)). The factors are
within 6.1·U² (exact where Sterbenz applies) and 2.02·U², the product 8.05·U² more, the root halves it and adds 5.31·U²:
w within 13.41·U² of √(1 − x²) relatively, which moves the angle by at most 0.51 of it.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The cofactor -/

/-- 1 + z for z.hi in (−1, 0] with no ±1 nearer than z.hi: within 6.1·U², exact for z.hi ≤ −1/2. -/
theorem oneSub_rel (b : Build) {z : DD ℝ} (o : z.Ok) (n : z.Ones) (h₀ : z.hi ≤ 0) (h₁ : -1 < z.hi) :
    RelDD (b.ddAddOne z 1) (1 + z.val) 6.1 := by
  have hU := U_val; have U₀ := U_pos
  have one := isDouble_one
  have nz : (Machine.ddNeg z).val = -z.val := by unfold DD.val Machine.ddNeg; ring
  obtain ⟨-, -, f⟩ := arcAbs_facts o.neg n.neg (by simp [Machine.ddNeg]; linarith)
    (.inl (by simp [Machine.ddNeg]; linarith))
  rw [nz] at f
  have f' : 0.49 * U ≤ 1 + z.val := by
    rcases f with ⟨h, -⟩ | h
    · simp [Machine.ddNeg] at h; linarith
    · linarith
  have p : 0 < 1 + z.val := lt_of_lt_of_le (by positivity) f'
  rcases le_total z.hi (-1 / 2) with h | h
  · obtain ⟨c₁, c₂⟩ := b.ddAddOne_cancel o one (by rw [abs_of_nonpos h₀]; linarith) (by rw [abs_of_nonpos h₀]; linarith)
      (by rw [abs_one]; norm_num) (by rw [abs_of_nonneg (by linarith), abs_of_nonpos h₀]; linarith)
      (by rw [abs_of_nonneg (by linarith), abs_one]; linarith)
    refine ⟨c₁, p, ?_⟩
    rw [c₂, show z.val + 1 - (1 + z.val) = 0 by ring, abs_zero]
    positivity
  · obtain ⟨c₁, c₂⟩ := b.ddAddOne_err o one (by
      rw [abs_of_nonpos h₀, abs_one, abs_of_nonneg (by linarith)]; linarith [Build.slack_pos])
    rw [abs_of_nonpos h₀, abs_one] at c₂
    refine ⟨c₁, p, ?_⟩
    have sm := (abs_le.1 o.small).1
    rw [abs_of_nonpos h₀] at sm
    have v : 0.4999 ≤ 1 + z.val := by unfold DD.val; rw [hU] at sm; nlinarith
    rw [show 1 + z.val = z.val + 1 by ring] at v ⊢
    refine c₂.trans ?_
    have : U * U * (-z.hi + 1) ≤ U * U * (3.05 * (z.val + 1)) := by gcongr; linarith
    nlinarith [mul_pos U₀ U₀]

/-- 1 + z for z.hi ≥ 0: within 2.02·U². -/
theorem onePlus_rel (b : Build) {z : DD ℝ} (o : z.Ok) (h₀ : 0 ≤ z.hi) : RelDD (b.ddAddOne z 1) (1 + z.val) 2.02 := by
  have c := RelDD.addOne b o h₀ (DD.val_nonneg o h₀) (k := 0) (by norm_num) (by simp)
  exact c.mono (by norm_num)

/-- **The cofactor** √((1 − x)(1 + x)) within 13.41·U² of √(1 − x²), for |x.hi| < 1 and no ±1 nearer than x.hi. -/
theorem cofactor_rel (b : Build) {X : DD ℝ} (o : X.Ok) (n : X.Ones) (h : |X.hi| < 1) :
    RelDD (b.asinCofactor X) (√(1 - X.val ^ 2)) 13.41 := by
  have hU := U_val; have U₀ := U_pos
  have nz : (Machine.ddNeg X).val = -X.val := by unfold DD.val Machine.ddNeg; ring
  have nh : (Machine.ddNeg X).hi = -X.hi := rfl
  obtain ⟨a₁, a₂⟩ := abs_lt.1 h
  -- both factors, and the product of their values
  have M : RelDD (b.ddMul (b.ddAddOne (Machine.ddNeg X) 1) (b.ddAddOne X 1)) (1 - X.val ^ 2) 16.17 := by
    have big : ∀ {p q : ℝ}, 0.49 * U ≤ p → 1 ≤ q → 1 / 2 ^ 250 ≤ p * q := fun {p q} hp hq => by
      have : (1 : ℝ) / 2 ^ 250 ≤ 0.49 * U := by rw [hU]; norm_num
      nlinarith
    have e : (1 + -X.val) * (1 + X.val) = 1 - X.val ^ 2 := by ring
    rcases le_total 0 X.hi with h₀ | h₀
    · have F₁ := oneSub_rel b o.neg n.neg (by rw [nh]; linarith) (by rw [nh]; linarith)
      have F₂ := onePlus_rel b o h₀
      rw [nz] at F₁
      obtain ⟨-, -, f⟩ := arcAbs_facts o n h₀ (.inl a₂)
      have f' : 0.49 * U ≤ 1 + -X.val := by
        rcases f with ⟨h', -⟩ | h'
        · linarith
        · linarith
      have v₀ := DD.val_nonneg o h₀
      have m := F₁.mul b F₂ (by norm_num) (by norm_num) (big f' (by linarith))
      rw [e] at m; exact m.mono (by norm_num)
    · have F₁ := onePlus_rel b o.neg (by rw [nh]; linarith)
      have F₂ := oneSub_rel b o n h₀ a₁
      rw [nz] at F₁
      obtain ⟨-, -, f⟩ := arcAbs_facts o.neg n.neg (by rw [nh]; linarith) (.inl (by rw [nh]; linarith))
      rw [nz] at f
      have f' : 0.49 * U ≤ 1 + X.val := by
        rcases f with ⟨h', -⟩ | h'
        · rw [nh] at h'; linarith
        · linarith
      have v₀ : X.val ≤ 0 := DD.val_nonpos o h₀
      have m := F₁.mul b F₂ (by norm_num) (by norm_num) (by rw [mul_comm]; exact big f' (by linarith))
      rw [e] at m; exact m.mono (by norm_num)
  have big : 1 / 2 ^ 250 ≤ 1 - X.val ^ 2 := by
    have := M.pos
    rcases le_total 0 X.hi with h₀ | h₀
    · obtain ⟨-, -, f⟩ := arcAbs_facts o n h₀ (.inl a₂)
      have v₀ := DD.val_nonneg o h₀
      have f' : 0.49 * U ≤ 1 - X.val := by rcases f with ⟨h', -⟩ | h' <;> linarith
      have : (1 : ℝ) / 2 ^ 250 ≤ 0.49 * U := by rw [hU]; norm_num
      nlinarith
    · have nz' := nz
      obtain ⟨-, -, f⟩ := arcAbs_facts o.neg n.neg (by rw [nh]; linarith) (.inl (by rw [nh]; linarith))
      rw [nz] at f
      have v₀ : X.val ≤ 0 := DD.val_nonpos o h₀
      have f' : 0.49 * U ≤ 1 + X.val := by rcases f with ⟨h', -⟩ | h' <;> [(rw [nh] at h'; linarith); linarith]
      have : (1 : ℝ) / 2 ^ 250 ≤ 0.49 * U := by rw [hU]; norm_num
      nlinarith
  exact (M.sqrt b (by norm_num) big).mono (by norm_num)

/-- At ±1 exactly the cofactor is 0. -/
theorem cofactor_one (b : Build) {X : DD ℝ} (h : |X.hi| = 1) (l : X.lo = 0) : b.asinCofactor X = ⟨0, 0⟩ := by
  have z := b.rnd_zero
  have o₁ := b.rnd_eq isDouble_one
  have n₁ : b.rnd (-1) = -1 := b.rnd_eq isDouble_one.neg
  have p : ∀ n (x y : ℝ), x = 0 ∨ y = 0 → b.prod n x y = 0 := fun n x y h => by
    unfold Machine.prod; rcases h with rfl | rfl <;> simp [z]
  have m₁ : ∀ y, b.ddMul ⟨0, 0⟩ y = ⟨0, 0⟩ := fun y => by
    simp [Machine.ddMul, Machine.twoProd, Machine.fastTwoSum, p, z]
  have m₂ : ∀ y, b.ddMul y ⟨0, 0⟩ = ⟨0, 0⟩ := fun y => by
    simp [Machine.ddMul, Machine.twoProd, Machine.fastTwoSum, p, z]
  have s : b.ddSqrt ⟨0, 0⟩ = ⟨0, 0⟩ := ddSqrt_zero b rfl
  have a₀ : b.ddAddOne ⟨-1, 0⟩ 1 = ⟨0, 0⟩ := by
    simp [Machine.ddAddOne, Machine.twoSum, Machine.fastTwoSum, z, o₁, n₁]
  obtain ⟨hi, lo⟩ := X
  simp only at h l
  subst l
  unfold Machine.asinCofactor
  rcases abs_eq (zero_le_one' ℝ) |>.1 h with rfl | rfl
  · have : Machine.ddNeg (⟨1, 0⟩ : DD ℝ) = ⟨-1, 0⟩ := by simp [Machine.ddNeg]
    rw [this, a₀, m₁, s]
  · have : b.ddAddOne (⟨-1, 0⟩ : DD ℝ) 1 = ⟨0, 0⟩ := a₀
    rw [this, m₂, s]

/-! ## The angles -/

theorem atan2R_arcsin {v : ℝ} (h : |v| ≤ 1) : atan2R v √(1 - v ^ 2) = arcsin v := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rcases h.lt_or_eq with h' | h'
  · obtain ⟨l₁, l₂⟩ := abs_lt.1 h'
    have W : 0 < √(1 - v ^ 2) := sqrt_pos.2 (by nlinarith)
    unfold atan2R; rw [ite_eq_left W, arcsin_eq_arctan ⟨l₁, l₂⟩]
  · have W : √(1 - v ^ 2) = 0 := by rw [sqrt_eq_zero'.2]; nlinarith [sq_abs v]
    rw [W]
    rcases abs_eq (zero_le_one' ℝ) |>.1 h' with rfl | rfl
    · simp [atan2R, arcsin_one]
    · simp [atan2R]

theorem atan2R_arccos {v : ℝ} (h : |v| ≤ 1) : atan2R √(1 - v ^ 2) v = arccos v := by
  rcases h.lt_or_eq with h' | h'
  · obtain ⟨l₁, l₂⟩ := abs_lt.1 h'
    have W : 0 < √(1 - v ^ 2) := sqrt_pos.2 (by nlinarith)
    rw [atan2R_swap _ _ W.ne', ite_eq_right (not_lt.2 W.le), ← arcsin_eq_arctan ⟨l₁, l₂⟩,
      arccos_eq_pi_div_two_sub_arcsin]
  · have W : √(1 - v ^ 2) = 0 := by rw [sqrt_eq_zero'.2]; nlinarith [sq_abs v]
    rw [W]
    rcases abs_eq (zero_le_one' ℝ) |>.1 h' with rfl | rfl
    · simp [atan2R, arccos_one]
    · simp [atan2R, arccos_neg_one]

/-! ## The kernel -/

set_option maxHeartbeats 2000000 in
/-- **The full kernel** of asin and acos within 35.2·U² (`full::Arc` is 36.3·U²), for a reading's double-double with
|x.hi| < 1, or ±1 exactly, that is 0 or past 2^-257 in magnitude. -/
theorem ddArcFull_err (b : Build) (acos : Bool) {X : DD ℝ} (o : X.Ok) (nX : X.Ones)
    (h₁ : |X.hi| < 1 ∨ (|X.hi| = 1 ∧ X.lo = 0)) (h₂ : X = ⟨0, 0⟩ ∨ 1 / 2 ^ 257 ≤ |X.hi|) :
    (b.ddArcFull acos X).Ok
      ∧ |(b.ddArcFull acos X).val - (if acos then arccos X.val else arcsin X.val)| ≤ 35.2 / 2 ^ 106 := by
  have hU := U_val; have U₀ := U_pos
  have UU : U * U = 1 / 2 ^ 106 := UU_val
  -- |x| ≤ 1
  have X₁ : |X.val| ≤ 1 := by
    rcases le_total 0 X.hi with h₀ | h₀
    · obtain ⟨v₀, v₁, -⟩ := arcAbs_facts o nX h₀
        (h₁.imp (fun h => by rwa [abs_of_nonneg h₀] at h) (fun h => by rwa [abs_of_nonneg h₀] at h))
      rw [abs_of_nonneg v₀]; exact v₁
    · obtain ⟨v₀, v₁, -⟩ := arcAbs_facts o.neg nX.neg (by simp [Machine.ddNeg]; linarith)
        (h₁.imp (by rw [abs_of_nonpos h₀]; simp [Machine.ddNeg]) (by rw [abs_of_nonpos h₀]; simp [Machine.ddNeg]))
      have nz : (Machine.ddNeg X).val = -X.val := by unfold DD.val Machine.ddNeg; ring
      rw [nz] at v₀ v₁
      rw [abs_of_nonpos (by linarith)]; exact v₁
  set W := √(1 - X.val ^ 2) with hW
  set w := b.asinCofactor X with hw
  -- the cofactor: 0 at ±1, else within 13.41·U² of W and in atan2's range
  have wk : w.Ok ∧ (w = ⟨0, 0⟩ ∨ (1 / 2 ^ 257 ≤ |w.hi| ∧ |w.hi| ≤ 2 ^ 381))
      ∧ |w.val - W| ≤ 13.42 * (U * U) * |w.val| := by
    rcases h₁ with h | ⟨h, l⟩
    · have R := cofactor_rel b o nX h
      obtain ⟨v₁, -, w₁, w₂⟩ := R.bounds (by norm_num)
      replace v₁ : 0.99999999 * W ≤ w.val := v₁
      replace w₁ : 0.9999998 * W ≤ w.hi := w₁
      replace w₂ : w.hi ≤ 1.0000002 * W := w₂
      have W₁ : W ≤ 1 := sqrt_le_one.2 (by nlinarith)
      have W₀ : 1 / 2 ^ 256 ≤ W := by
        have p := R.pos
        rw [hW, show (1 : ℝ) / 2 ^ 256 = √((1 / 2 ^ 256) ^ 2) by rw [sqrt_sq (by positivity)]]
        refine sqrt_le_sqrt ?_
        -- 1 − x² ≥ 0.49·U
        rcases le_total 0 X.hi with h₀ | h₀
        · obtain ⟨v₀, -, f⟩ := arcAbs_facts o nX h₀ (.inl (by rwa [abs_of_nonneg h₀] at h))
          have f' : 0.49 * U ≤ 1 - X.val := by
            rcases f with ⟨h', -⟩ | h'
            · rw [abs_of_nonneg h₀] at h; linarith
            · linarith
          have : ((1 : ℝ) / 2 ^ 256) ^ 2 ≤ 0.49 * U := by rw [hU]; norm_num
          nlinarith
        · obtain ⟨-, -, f⟩ := arcAbs_facts o.neg nX.neg (by simp [Machine.ddNeg]; linarith)
            (.inl (by simp [Machine.ddNeg]; rw [abs_of_nonpos h₀] at h; linarith))
          have nz : (Machine.ddNeg X).val = -X.val := by unfold DD.val Machine.ddNeg; ring
          rw [nz] at f
          have v₀ : X.val ≤ 0 := DD.val_nonpos o h₀
          have f' : 0.49 * U ≤ 1 + X.val := by
            rcases f with ⟨h', -⟩ | h'
            · simp [Machine.ddNeg] at h'; rw [abs_of_nonpos h₀] at h; linarith
            · linarith
          have : ((1 : ℝ) / 2 ^ 256) ^ 2 ≤ 0.49 * U := by rw [hU]; norm_num
          nlinarith
      have wv : 0 < w.val := by have := R.pos; linarith
      refine ⟨R.ok, .inr ⟨?_, ?_⟩, ?_⟩
      · rw [abs_of_pos (by linarith), half_pow 256]
        have : 0.9999998 * (1 / 2 ^ 256) ≤ 0.9999998 * W := by gcongr
        have : (0 : ℝ) ≤ 1 / 2 ^ 256 := by positivity
        linarith
      · rw [abs_of_pos (by linarith)]
        have t : (1.0000002 : ℝ) ≤ 2 ^ 381 :=
          (by norm_num : (1.0000002 : ℝ) ≤ 2 ^ 1).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
        have : 1.0000002 * W ≤ 1.0000002 * 1 := by gcongr
        exact w₂.trans (le_trans (by linarith) t)
      · rw [abs_of_pos wv]
        refine R.err.trans ?_
        have : 13.41 * (U * U) * W ≤ 13.41 * (U * U) * (w.val / 0.99999999) := by
          gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
        have q : 13.41 * (U * U) * (w.val / 0.99999999) ≤ 13.42 * (U * U) * w.val := by
          rw [show 13.41 * (U * U) * (w.val / 0.99999999) = (13.41 / 0.99999999) * (U * U * w.val) by ring,
            show 13.42 * (U * U) * w.val = 13.42 * (U * U * w.val) by ring]
          gcongr; norm_num
        linarith
    · have e := cofactor_one b h l
      have X1 : X.val ^ 2 = 1 := by
        have : X.val = X.hi := by unfold DD.val; rw [l, add_zero]
        rw [this, ← sq_abs, h]; norm_num
      have W0 : W = 0 := by rw [hW, X1, sub_self, sqrt_zero]
      refine ⟨by rw [hw, e]; exact ⟨isDouble_zero, isDouble_zero, by simp⟩, .inl e, ?_⟩
      rw [hw, e, W0]; simp [DD.val]
  obtain ⟨wO, wR, wE⟩ := wk
  have β₁ : 13.42 * (U * U) ≤ 1 / 2 ^ 50 := by rw [UU]; norm_num
  have β₀ : 0 ≤ 13.42 * (U * U) := by positivity
  have XR : X = ⟨0, 0⟩ ∨ (1 / 2 ^ 257 ≤ |X.hi| ∧ |X.hi| ≤ 2 ^ 381) := by
    refine h₂.imp id (fun h => ⟨h, ?_⟩)
    have t : (1 : ℝ) ≤ 2 ^ 381 := one_le_pow₀ (by norm_num)
    rcases h₁ with h | ⟨h, -⟩
    · exact h.le.trans t
    · rw [h]; exact t
  have zero : |X.val - X.val| ≤ 0 * |X.val| := by simp
  unfold Machine.ddArcFull
  dsimp only
  rw [← hw]
  cases acos with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨k₁, k₂⟩ := ddAtan2_err b true o wO XR wR
    have m := atan2_move zero wE le_rfl (by norm_num) β₀ β₁
    rw [atan2R_arcsin X₁] at m
    refine ⟨k₁, ?_⟩
    calc _ = |((b.ddAtan2 true X w).val - atan2R X.val w.val) + (atan2R X.val w.val - arcsin X.val)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 28.3 / 2 ^ 106 + 0.51 * (0 + 13.42 * (U * U)) := add_le_add (by simpa [angleBound] using k₂) m
      _ ≤ _ := by rw [UU]; norm_num
  | true =>
    simp only [ite_true]
    obtain ⟨k₁, k₂⟩ := ddAtan2_err b true wO o wR XR
    have m := atan2_move wE zero β₀ β₁ le_rfl (by norm_num)
    rw [atan2R_arccos X₁] at m
    refine ⟨k₁, ?_⟩
    calc _ = |((b.ddAtan2 true w X).val - atan2R w.val X.val) + (atan2R w.val X.val - arccos X.val)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 28.3 / 2 ^ 106 + 0.51 * (13.42 * (U * U) + 0) := add_le_add (by simpa [angleBound] using k₂) m
      _ ≤ _ := by rw [UU]; norm_num

end Libq
