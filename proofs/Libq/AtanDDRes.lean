module

public import Libq.AtanDDK

/-!
# atan and atan2 of the double-double tier: the results

`atan_reduce` and an angle kernel in each octant, then `kernels::atan` and `kernels::atan2`
(include/q/math/detail/dd.hpp) at the double-doubles that `dd_read` gives, with the bounds that `dd_attempt` and
`dd_attempt_atan2` (include/q/math/detail/tiers.hpp) add for the inputs.
-/

@[expose] public section

namespace Libq
open Real

/-- The angle of a point in octant `oct` whose smaller coordinate over the larger is r. -/
noncomputable def octVal (oct : ℕ) (r : ℝ) : ℝ :=
  if oct = 0 then arctan r else if oct = 1 then π / 2 - arctan r else if oct = 2 then π - arctan r else π / 2 + arctan r

theorem octVal_split (oct j : ℕ) {r t : ℝ} (h : arctan ((j : ℝ) / 64) + arctan t = arctan r) :
    octVal oct r = angleVal oct j + (if oct = 1 ∨ oct = 2 then -1 else 1) * arctan t := by
  unfold octVal angleVal; dsimp only
  rw [← h]
  split_ifs <;> first | ring1 | omega

theorem angleVal_bounds {oct j : ℕ} (hj : j ≤ 64) : 0 ≤ angleVal oct j ∧ angleVal oct j ≤ 3.1416 := by
  have hτ₀ : (0 : ℝ) ≤ (j : ℝ) / 64 := by positivity
  have a₀ : 0 ≤ arctan ((j : ℝ) / 64) := arctan_nonneg.2 hτ₀
  have a₁ : arctan ((j : ℝ) / 64) ≤ π / 4 := by
    rw [← arctan_one]; exact arctan_le_arctan_iff.2 (by rw [div_le_one (by norm_num)]; exact_mod_cast hj)
  have π₁ := pi_lt_d4; have π₀ := pi_gt_d4
  unfold angleVal; dsimp only
  split_ifs <;> constructor <;> linarith

/-- What the kernel of a tier is within: the lean one 1.7701·10^-22, the full one 28.3·U². -/
noncomputable def angleBound (full : Bool) : ℝ := if full then 28.3 / 2 ^ 106 else 1.7701e-22

set_option maxHeartbeats 4000000 in
/-- **One octant**: `Set::angle(atan_reduce(n, d, q0, oct))` for 0 ≤ n ≤ d, q0 within a rounding of n.hi/d.hi. -/
theorem ddOctant_err (b : Build) (full : Bool) {n d : DD ℝ} {q0 : ℝ} {oct : ℕ} (hn : n.Ok) (hd : d.Ok)
    (n₀ : 0 ≤ n.hi) (nd : n.hi ≤ d.hi) (d₁ : 1 / 2 ^ 258 ≤ d.hi) (d₂ : d.hi ≤ 2 ^ 390) (nz : n.hi = 0 ∨ 1 / 2 ^ 260 ≤ n.hi)
    (q₀ : 0 ≤ q0) (q₁ : q0 ≤ 1) (hq : |q0 - n.hi / d.hi| ≤ U * (n.hi / d.hi) + η) (ho : oct ≤ 3) :
    (b.ddOctant full n d q0 oct).Ok ∧ |(b.ddOctant full n d q0 oct).val - octVal oct (n.val / d.val)| ≤ angleBound full := by
  have U₀ := U_pos; have hη := η_pos; have hU := U_val
  have η₁ : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  have d₀ : 0 < d.hi := lt_of_lt_of_le (by positivity) d₁
  unfold Machine.ddOctant; dsimp only
  set j := b.atanStep q0 with hj
  -- j: the step nearest 64·q0
  have r₁ := b.rnd_err (q0 * 64)
  have nr := abs_le.1 (b.nint_near (b.rnd (q0 * 64)))
  have hj' : (j : ℝ) = b.nint (b.rnd (q0 * 64)) := rfl
  have R₀ : 0 ≤ b.rnd (q0 * 64) := b.rnd_nonneg (by linarith)
  have R₁ : b.rnd (q0 * 64) ≤ 64 := by
    calc b.rnd (q0 * 64) ≤ b.rnd 64 := b.rnd_mono (by linarith)
      _ = 64 := b.rnd_eq (by simpa using isDouble_int (n := 64) (by norm_num))
  have j₀ : 0 ≤ j := by
    have : (-1 : ℝ) < j := by rw [hj']; linarith
    exact_mod_cast (show (-1 : ℤ) < j by exact_mod_cast this)
  have j₁ : j ≤ 64 := by
    have : (j : ℝ) < 65 := by rw [hj']; linarith
    have : j < 65 := by exact_mod_cast this
    omega
  have jq : |(j : ℝ) / 64 - q0| ≤ 1 / 128 + U * q0 + η := by
    have e : (j : ℝ) / 64 - q0 = ((j : ℝ) - b.rnd (q0 * 64)) / 64 + (b.rnd (q0 * 64) - q0 * 64) / 64 := by ring
    rw [e]
    have k₁ : |((j : ℝ) - b.rnd (q0 * 64)) / 64| ≤ 1 / 128 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), div_le_iff₀ (by norm_num), abs_le, hj']; constructor <;> linarith
    have k₂ : |(b.rnd (q0 * 64) - q0 * 64) / 64| ≤ U * q0 + η := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), div_le_iff₀ (by norm_num)]
      rw [abs_of_nonneg (by linarith : 0 ≤ q0 * 64)] at r₁
      nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  -- n/d against n.hi/d.hi
  have nl := hn.small; rw [abs_of_nonneg n₀] at nl
  have dl := hd.small; rw [abs_of_pos d₀] at dl
  have dv₁ : 0.9999 * d.hi ≤ d.val := by unfold DD.val; have := U_le d₀.le; linarith [neg_abs_le d.lo]
  have D₀ : 0 < d.val := by linarith
  have N₀ : 0 ≤ n.val := DD.val_nonneg hn n₀
  set r₀ := n.hi / d.hi with hr₀
  have r₀₀ : 0 ≤ r₀ := div_nonneg n₀ d₀.le
  have r₀₁ : r₀ ≤ 1 := by rw [hr₀, div_le_one d₀]; exact nd
  have Rr : |n.val / d.val - r₀| ≤ 2.0003 * U * r₀ := by
    rw [hr₀, div_sub_div _ _ D₀.ne' d₀.ne', abs_div, abs_of_pos (mul_pos D₀ d₀), div_le_iff₀ (mul_pos D₀ d₀)]
    have e : n.val * d.hi - d.val * n.hi = n.lo * d.hi - d.lo * n.hi := by unfold DD.val; ring
    rw [e]
    have k : |n.lo * d.hi - d.lo * n.hi| ≤ 2 * U * (n.hi * d.hi) := by
      have := abs_sub (n.lo * d.hi) (d.lo * n.hi)
      rw [abs_mul, abs_mul, abs_of_pos d₀, abs_of_nonneg n₀] at this
      have : |n.lo| * d.hi ≤ U * n.hi * d.hi := by gcongr
      have : |d.lo| * n.hi ≤ U * d.hi * n.hi := by gcongr
      nlinarith
    have k₂ : 2 * U * (n.hi * d.hi) ≤ 2.0003 * U * (n.hi / d.hi) * (d.val * d.hi) := by
      have e : n.hi / d.hi * (d.val * d.hi) = n.hi * d.val := by field_simp
      rw [mul_assoc (2.0003 * U), e]
      have : n.hi * (0.9999 * d.hi) ≤ n.hi * d.val := by gcongr
      nlinarith [mul_nonneg n₀ d₀.le]
    linarith
  have small : |n.val - (j : ℝ) / 64 * d.val| ≤ 0.0078126 * d.val := by
    have e : n.val - (j : ℝ) / 64 * d.val = d.val * (n.val / d.val - (j : ℝ) / 64) := by field_simp
    rw [e, abs_mul, abs_of_pos D₀, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ D₀.le
    have := abs_sub_le (n.val / d.val) r₀ q0
    have := abs_sub_le (n.val / d.val) q0 ((j : ℝ) / 64)
    rw [abs_sub_comm] at jq hq
    have : U * r₀ ≤ U := by nlinarith
    have : U * q0 ≤ U := by nlinarith
    rw [hU] at *; linarith
  obtain ⟨tt₁, tE, tOk⟩ := atanT_err b hn hd j₀ j₁ n₀ nd d₁ d₂ nz small
  set t := b.ddAtanT n d j
  set c : ℝ := (j : ℝ) / 64 with hc
  set tt := (n.val - c * d.val) / (d.val + c * n.val) with htt
  -- the table's entry
  have jn : j.toNat ≤ 64 := by omega
  have jc : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg j₀
  have A := angleTable_near b (oct := oct) jn
  obtain ⟨B₀, B₁⟩ := angleVal_bounds (oct := oct) jn
  set B := angleVal oct j.toNat
  set side : ℝ := if oct = 1 ∨ oct = 2 then -1 else 1 with hside
  have hs : side = 1 ∨ side = -1 := by rw [hside]; split_ifs <;> simp
  obtain ⟨sa, -⟩ := side_cases hs
  -- the angle splits at c
  have c₁ : |c| ≤ 1 := by rw [hc, abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact_mod_cast j₁
  have split : octVal oct (n.val / d.val) = B + side * arctan tt := by
    have c₀ : 0 ≤ c := by rw [hc]; positivity
    refine octVal_split oct j.toNat ?_
    rw [jc, ← hc]
    refine arctan_add_step c₁ (mul_nonneg (div_nonneg N₀ D₀.le) c₀) ?_ (by linarith [abs_nonneg tt])
    have h₁ : d.val + c * n.val ≠ 0 := by have : 0 ≤ c * n.val := mul_nonneg c₀ N₀; linarith
    have h₂ : 1 + n.val / d.val * c ≠ 0 := by have : 0 ≤ n.val / d.val * c := mul_nonneg (div_nonneg N₀ D₀.le) c₀; linarith
    rw [htt, div_eq_div_iff h₁ h₂]
    field_simp
  rw [split]
  -- the base, and what the kernels ask of t
  have hB0 : (b.angleTable oct j.toNat = ⟨0, 0⟩ ∧ t.Ok) ∨ 0.0156 ≤ B := by
    by_cases h0 : oct = 0 ∧ j = 0
    · left
      obtain ⟨ho0, hj0⟩ := h0
      refine ⟨by rw [ho0, hj0]; exact angleTable_zero b, ?_⟩
      rcases tOk with h | ⟨-, -, -, -, h⟩
      · exact h
      · omega
    · right; exact angleVal_ge ho jn (by omega)
  have UU : U * U = 1 / 2 ^ 106 := UU_val
  have Ut : |side * arctan t.val - side * arctan tt| ≤ 12 * (U * U) := by
    rw [← mul_sub, abs_mul, sa, one_mul]; exact (arctan_lip _ _).trans tE
  have tv : |t.val| ≤ 0.0078127 := by
    have := abs_sub_abs_le_abs_sub t.val tt; rw [UU] at tE; linarith
  cases full
  · -- the lean kernel
    have K : (b.leanAngle t (b.angleTable oct j.toNat) side).Ok ∧
        |(b.leanAngle t (b.angleTable oct j.toNat) side).val - (B + side * arctan t.val)| ≤ 1.77e-22 := by
      rcases tOk with tO | ⟨d₁', -, h₁, h₂, hj1⟩
      · have th := tO.hi_le
        have th₁ : |t.hi| ≤ 0.007813 := by rw [hU] at th; nlinarith [abs_nonneg t.val]
        have tl := tO.small
        have tl₁ : |t.lo| ≤ 8.7e-19 := by
          have : U * |t.hi| ≤ U * 0.007813 := by gcongr
          rw [hU] at this tl; linarith
        have tl₂ : |t.lo| * (|t.hi| + |t.lo|) ^ 2 ≤ 5.3e-23 := by
          have k₁ : |t.lo| ≤ U * 0.007813 := tl.trans (by gcongr)
          have k₂ : |t.hi| + |t.lo| ≤ 0.0078131 := by rw [hU] at k₁; linarith
          calc |t.lo| * (|t.hi| + |t.lo|) ^ 2 ≤ (U * 0.007813) * 0.0078131 ^ 2 := by gcongr
            _ ≤ _ := by rw [hU]; norm_num
        exact leanAngle_err b hs A.ok A.err B₀ B₁ (hB0.imp (fun h => ⟨h.1, tl⟩) id) tO.hi th₁ tl₁ tl₂
      · have hB : 0.0156 ≤ B := angleVal_ge ho jn (.inr (by omega))
        have e : (1 : ℝ) / 2 ^ 135 ≤ 1e-40 := by norm_num
        refine leanAngle_err b hs A.ok A.err B₀ B₁ (.inr hB) d₁' (by linarith) (by linarith) ?_
        have : |t.hi| + |t.lo| ≤ 1 := by linarith
        calc |t.lo| * (|t.hi| + |t.lo|) ^ 2 ≤ 1e-40 * 1 ^ 2 := by gcongr; linarith
          _ ≤ _ := by norm_num
    refine ⟨K.1, ?_⟩
    change |(b.leanAngle t (b.angleTable oct j.toNat) side).val - (B + side * arctan tt)| ≤ 1.7701e-22
    calc _ = |((b.leanAngle t (b.angleTable oct j.toNat) side).val - (B + side * arctan t.val))
          + (side * arctan t.val - side * arctan tt)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1.77e-22 + 12 * (U * U) := add_le_add K.2 Ut
      _ ≤ _ := by rw [UU]; norm_num
  · -- the full kernel
    have K := fullAngle_err b (t := t) (base := b.angleTable oct j.toNat) hs A.ok A.err B₀ B₁ (by
      rcases tOk with tO | ⟨-, -, h₁, h₂, hj1⟩
      · exact .inl ⟨tO, by linarith, hB0.imp (fun h => h.1) id⟩
      · refine .inr ⟨h₁, h₂, ?_⟩
        exact angleVal_ge ho jn (.inr (by omega)))
    refine ⟨K.1, ?_⟩
    change |(b.fullAngle t (b.angleTable oct j.toNat) side).val - (B + side * arctan tt)| ≤ 28.3 / 2 ^ 106
    calc _ = |((b.fullAngle t (b.angleTable oct j.toNat) side).val - (B + side * arctan t.val))
          + (side * arctan t.val - side * arctan tt)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 16.2 / 2 ^ 106 + 12 * (U * U) := add_le_add K.2 Ut
      _ ≤ _ := by rw [UU]; norm_num

/-! ## atan -/

/-- The kernels' bound `Set::Angle`, as `cases.cpp` prints it. -/
structure DdAtanSize where
  Angle : Bool → ℝ
  hLean : 1.736e-22 ≤ Angle false
  hFull : 27.8 / 2 ^ 106 ≤ Angle true

theorem DdAtanSize.ge (size : DdAtanSize) (full : Bool) : angleBound full ≤ 1.02 * size.Angle full ∧ 1 / 2 ^ 120 ≤ size.Angle full
    ∧ 0 ≤ angleBound full := by
  have h₁ := size.hLean; have h₂ := size.hFull
  cases full
  · simp only [angleBound]; norm_num at h₁ ⊢; exact ⟨by linarith, by linarith⟩
  · simp only [angleBound]; norm_num at h₂ ⊢; exact ⟨by linarith, by linarith⟩

/-- A reading of 0, or of a value from 2^-256 to 2^380 in magnitude. -/
theorem ddRead_range (b : Build) {x : ℚ} {rd : DdReading} (h : rd.Fits x) (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|)
    (x₁ : |(x : ℝ)| ≤ 2 ^ 380) :
    b.ddRead (x : ℝ) rd = ⟨0, 0⟩ ∨ (1 / 2 ^ 257 ≤ |(b.ddRead (x : ℝ) rd).hi| ∧ |(b.ddRead (x : ℝ) rd).hi| ≤ 2 ^ 381) := by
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
    have v' := o.hi_le
    have a : |(x : ℝ)| ≤ |(b.ddRead (x : ℝ) rd).val| + |(b.ddRead (x : ℝ) rd).val - x| := by
      calc |(x : ℝ)| = |(b.ddRead (x : ℝ) rd).val - ((b.ddRead (x : ℝ) rd).val - x)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have a' : |(b.ddRead (x : ℝ) rd).val| ≤ |(x : ℝ)| + |(b.ddRead (x : ℝ) rd).val - x| := by
      calc _ = |(x : ℝ) + ((b.ddRead (x : ℝ) rd).val - x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have e : (1 : ℝ) / 2 ^ 257 = 1 / 2 * (1 / 2 ^ 256) := half_pow 256
    have e' : (2 : ℝ) ^ 381 = 2 ^ 380 * 2 := pow_succ 2 380
    have w₀ : (0 : ℝ) ≤ 2 ^ 380 := by positivity
    have r' : 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ 1e-30 * |(x : ℝ)| := by gcongr; norm_num
    rw [U_val] at v v'
    constructor
    · rw [e]; generalize (1 : ℝ) / 2 ^ 256 = w at *; linarith
    · rw [e']; generalize (2 : ℝ) ^ 380 = w at *
      calc _ ≤ (1 + 2 * (1 / 9007199254740992)) * |(b.ddRead (x : ℝ) rd).val| := v'
        _ ≤ (1 + 2 * (1 / 9007199254740992)) * (w + 1e-30 * w) := by
          gcongr; have := mul_le_mul_of_nonneg_left x₁ (show (0 : ℝ) ≤ 1e-30 by norm_num); linarith only [a', r, r', x₁, this]
        _ ≤ w * 2 := by nlinarith only [w₀]

theorem timesSign_eq_signed (X : DD ℝ) : Machine.ddTimesSign X (if X.hi < 0 then -1 else 1) = Machine.ddSigned X X := by
  unfold Machine.ddTimesSign Machine.ddSigned Machine.ddNeg; split_ifs <;> simp

theorem hi_neg_iff {X : DD ℝ} (o : X.Ok) : X.hi < 0 ↔ X.val < 0 := by
  have l := abs_le.1 o.small
  have := U_le (abs_nonneg X.hi)
  constructor
  · intro h; rw [abs_of_neg h] at l this; unfold DD.val; linarith
  · intro h; by_contra h'; push Not at h'; rw [abs_of_nonneg h'] at l this; unfold DD.val at h; linarith

theorem one_ok : (⟨1, 0⟩ : DD ℝ).Ok := ⟨isDouble_one, isDouble_zero, by simp [U_pos.le]⟩

theorem one_val : (⟨1, 0⟩ : DD ℝ).val = 1 := by simp [DD.val]

theorem inv_pow_le_one (k : ℕ) : (1 : ℝ) / 2 ^ k ≤ 1 := by
  rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

theorem sign_mul_abs {v : ℝ} : (if v < 0 then -1 else 1) * |v| = v := by
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.1 h)]; ring

set_option maxHeartbeats 1000000 in
/-- **`kernels::atan`** at a double-double 0 or from 2^-257 to 2^381 in magnitude. -/
theorem ddAtan_err (b : Build) (full : Bool) {X : DD ℝ} (o : X.Ok)
    (hX : X = ⟨0, 0⟩ ∨ (1 / 2 ^ 257 ≤ |X.hi| ∧ |X.hi| ≤ 2 ^ 381)) :
    (b.ddAtan full X).Ok ∧ |(b.ddAtan full X).val - arctan X.val| ≤ angleBound full := by
  have U₀ := U_pos; have hη := η_pos
  unfold Machine.ddAtan; dsimp only
  rw [timesSign_eq_signed X]
  obtain ⟨ao, av, ah⟩ := ddSigned_abs o
  set a := Machine.ddSigned X X
  set s : ℝ := if X.hi < 0 then -1 else 1 with hs'
  have hs : s = 1 ∨ s = -1 := by rw [hs']; split_ifs <;> simp
  obtain ⟨sa, -⟩ := side_cases hs
  have a₀ : 0 ≤ a.hi := by rw [ah]; exact abs_nonneg _
  have ar : a.hi = 0 ∨ (1 / 2 ^ 257 ≤ a.hi ∧ a.hi ≤ 2 ^ 381) := by
    rcases hX with h | h
    · left; rw [ah, h, abs_zero]
    · right; rwa [ah]
  have key : (if a.hi ≤ 1 then b.ddOctant full a ⟨1, 0⟩ a.hi 0 else b.ddOctant full ⟨1, 0⟩ a (b.rnd (1 / a.hi)) 1).Ok
      ∧ |(if a.hi ≤ 1 then b.ddOctant full a ⟨1, 0⟩ a.hi 0 else b.ddOctant full ⟨1, 0⟩ a (b.rnd (1 / a.hi)) 1).val
        - arctan a.val| ≤ angleBound full := by
    split_ifs with h₁
    · have K := ddOctant_err b full (q0 := a.hi) (oct := 0) ao one_ok a₀ h₁ (inv_pow_le_one 258)
        (one_le_pow₀ (by norm_num))
        (ar.imp id (fun h => le_trans (pow_le_pow' (by norm_num)) h.1)) a₀ h₁
        (by show |a.hi - a.hi / 1| ≤ U * (a.hi / 1) + η
            rw [div_one, sub_self, abs_zero]; have := mul_nonneg U₀.le a₀; linarith) (by norm_num)
      rw [one_val, div_one] at K
      simpa [octVal] using K
    · push Not at h₁
      have a₁ : 0 < a.hi := by linarith
      have r₁ := b.rnd_err (1 / a.hi)
      rw [abs_of_pos (one_div_pos.2 a₁)] at r₁
      have K := ddOctant_err b full (n := ⟨1, 0⟩) (d := a) (q0 := b.rnd (1 / a.hi)) (oct := 1) one_ok ao (by norm_num)
        h₁.le ((inv_pow_le_one 258).trans h₁.le)
        (by rcases ar with h | h; · linarith
            · exact h.2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        (.inr (inv_pow_le_one 260)) (b.rnd_nonneg (one_div_pos.2 a₁).le)
        (by calc b.rnd (1 / a.hi) ≤ b.rnd 1 := b.rnd_mono (by rw [div_le_one a₁]; exact h₁.le)
              _ = 1 := b.rnd_eq isDouble_one)
        r₁ (by norm_num)
      refine ⟨K.1, ?_⟩
      have v₀ : 0 < a.val := by rw [av]; exact abs_pos.2 (fun h => by
        have := o.hi_le; rw [h, abs_zero, mul_zero] at this; rw [ah] at a₁; linarith)
      have e : octVal 1 ((⟨1, 0⟩ : DD ℝ).val / a.val) = arctan a.val := by
        rw [one_val, one_div]
        simp only [octVal, one_ne_zero, ite_false, ite_true]
        rw [arctan_inv_of_pos v₀]; ring
      rw [← e]; exact K.2
  obtain ⟨k₁, k₂⟩ := key
  obtain ⟨p₁, p₂, p₃⟩ := timesSign_parts (x := if a.hi ≤ 1 then b.ddOctant full a ⟨1, 0⟩ a.hi 0
    else b.ddOctant full ⟨1, 0⟩ a (b.rnd (1 / a.hi)) 1) hs
  refine ⟨timesSign_ok hs k₁, ?_⟩
  rw [p₃]
  have e : arctan X.val = s * arctan a.val := by
    rw [av]
    have : s = if X.val < 0 then -1 else 1 := by rw [hs']; simp only [hi_neg_iff o]
    rw [this]
    split_ifs with h
    · rw [abs_of_neg h, arctan_neg]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  rw [e, ← mul_sub, abs_mul, sa, one_mul]
  exact k₂

noncomputable def ddAtanValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ := b.ddAtan full (b.ddRead x rd)
noncomputable def ddAtanBound (b : Build) (size : DdAtanSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  b.ddInputBound rd (size.Angle full) (b.ddRead (x : ℝ) rd).hi 1

/-- **atan on the double-double tier**, for x 0 or from 2^-256 to 2^380 in magnitude. -/
theorem ddAtan_result (b : Build) (size : DdAtanSize) {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 2 ^ 380)
    {rd : DdReading} (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddAtanValue b x rd full) (ddAtanBound b size x rd full) (arctan x) := by
  obtain ⟨o, -, -⟩ := ddRead_near b hrd
  obtain ⟨k₁, k₂⟩ := ddAtan_err b full o (ddRead_range b hrd x₀ x₁)
  obtain ⟨g₁, g₂, g₃⟩ := size.ge full
  have hη : 500 * η * (1 + 1) ≤ size.Angle full := by
    have h₁ : η ≤ 1 / 2 ^ 130 := η_tiny.trans (pow_le_pow' (by norm_num))
    have : (1000 : ℝ) * (1 / 2 ^ 130) ≤ 1 / 2 ^ 120 := by norm_num
    linarith
  refine dd_result b hrd (f := arctan) k₁ g₃ k₂ (by linarith) zero_le_one hη (fun h => ?_)
  refine (arctan_lip _ _).trans (h.trans ?_)
  have := (abs_nonneg _).trans h
  rw [mul_one]; linarith

/-! ## atan2 -/

theorem angleBound_nonneg (full : Bool) : 0 ≤ angleBound full := by
  unfold angleBound; split_ifs <;> norm_num

/-- The angle by the octants where |y| ≤ |x| would be: any x ≠ 0. -/
theorem atan2R_noswap {y x : ℝ} (hx : x ≠ 0) :
    atan2R y x = (if y < 0 then -1 else 1) * octVal (2 * (if x < 0 then 1 else 0) + 0) (|y| / |x|) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have o : 2 * (if x < 0 then (1 : ℕ) else 0) + 0 = 2 := by simp [h]
    rw [o]
    have v : octVal 2 (|y| / |x|) = π - arctan (|y| / |x|) := by simp [octVal]
    rw [v, abs_of_neg h]
    have a : atan2R y x = if 0 ≤ y then arctan (y / x) + π else arctan (y / x) - π := by
      unfold atan2R; rw [ite_eq_right (by linarith), ite_eq_left h]
    rw [a]
    by_cases hy : y < 0
    · rw [ite_eq_right (not_le.2 hy), ite_eq_left hy, abs_of_neg hy, show y / x = -y / -x by ring]; ring
    · push Not at hy
      rw [ite_eq_left hy, ite_eq_right (not_lt.2 hy), abs_of_nonneg hy, show y / x = -(y / -x) by ring, arctan_neg]; ring
  · have o : 2 * (if x < 0 then (1 : ℕ) else 0) + 0 = 0 := by simp [not_lt.2 h.le]
    rw [o]
    have v : octVal 0 (|y| / |x|) = arctan (|y| / |x|) := by simp [octVal]
    rw [v, abs_of_pos h]
    have a : atan2R y x = arctan (y / x) := by unfold atan2R; rw [ite_eq_left h]
    rw [a]
    by_cases hy : y < 0
    · rw [ite_eq_left hy, abs_of_neg hy, show -y / x = -(y / x) by ring, arctan_neg]; ring
    · rw [ite_eq_right hy, abs_of_nonneg (not_lt.1 hy)]; ring

/-- And where |y| > |x| would be: any y ≠ 0. -/
theorem atan2R_swapOct {y x : ℝ} (hy : y ≠ 0) :
    atan2R y x = (if y < 0 then -1 else 1) * octVal (2 * (if x < 0 then 1 else 0) + 1) (|x| / |y|) := by
  rw [atan2R_swap y x hy]
  have v₁ : ∀ r, octVal 1 r = π / 2 - arctan r := fun r => by simp [octVal]
  have v₃ : ∀ r, octVal 3 r = π / 2 + arctan r := fun r => by simp [octVal]
  rcases lt_or_gt_of_ne hy with h | h
  · rw [ite_eq_left h, ite_eq_left h, abs_of_neg h]
    by_cases hx : x < 0
    · rw [ite_eq_left hx, show 2 * 1 + 1 = 3 by rfl, v₃, abs_of_neg hx, show x / y = -x / -y by ring]; ring
    · rw [ite_eq_right hx, show 2 * 0 + 1 = 1 by rfl, v₁, abs_of_nonneg (not_lt.1 hx), show x / y = -(x / -y) by ring,
        arctan_neg]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), abs_of_pos h]
    by_cases hx : x < 0
    · rw [ite_eq_left hx, show 2 * 1 + 1 = 3 by rfl, v₃, abs_of_neg hx, show x / y = -(-x / y) by ring, arctan_neg]; ring
    · rw [ite_eq_right hx, show 2 * 0 + 1 = 1 by rfl, v₁, abs_of_nonneg (not_lt.1 hx)]; ring

theorem DD.val_eq_zero {X : DD ℝ} (o : X.Ok) (h : X.hi = 0) : X.val = 0 := by
  have l := o.small; rw [h, abs_zero, mul_zero] at l
  unfold DD.val; rw [h, abs_nonpos_iff.1 l, add_zero]

theorem DD.hi_ne_zero {X : DD ℝ} (o : X.Ok) (h : X.val ≠ 0) : X.hi ≠ 0 := fun h' => h (DD.val_eq_zero o h')

set_option maxHeartbeats 2000000 in
/-- **`kernels::atan2`** at double-doubles each 0 or from 2^-257 to 2^381 in magnitude. -/
theorem ddAtan2_err (b : Build) (full : Bool) {Y X : DD ℝ} (oY : Y.Ok) (oX : X.Ok)
    (hY : Y = ⟨0, 0⟩ ∨ (1 / 2 ^ 257 ≤ |Y.hi| ∧ |Y.hi| ≤ 2 ^ 381)) (hX : X = ⟨0, 0⟩ ∨ (1 / 2 ^ 257 ≤ |X.hi| ∧ |X.hi| ≤ 2 ^ 381)) :
    (b.ddAtan2 full Y X).Ok ∧ |(b.ddAtan2 full Y X).val - atan2R Y.val X.val| ≤ angleBound full := by
  have U₀ := U_pos; have hη := η_pos
  unfold Machine.ddAtan2; dsimp only
  rw [timesSign_eq_signed Y, timesSign_eq_signed X]
  obtain ⟨Ao, Av, Ah⟩ := ddSigned_abs oY
  obtain ⟨Co, Cv, Ch⟩ := ddSigned_abs oX
  set A := Machine.ddSigned Y Y
  set C := Machine.ddSigned X X
  set s : ℝ := if Y.hi < 0 then -1 else 1 with hs'
  have hs : s = 1 ∨ s = -1 := by rw [hs']; split_ifs <;> simp
  obtain ⟨sa, -⟩ := side_cases hs
  have sY : s = if Y.val < 0 then -1 else 1 := by rw [hs']; simp only [hi_neg_iff oY]
  have A₀ : 0 ≤ A.hi := by rw [Ah]; exact abs_nonneg _
  have C₀ : 0 ≤ C.hi := by rw [Ch]; exact abs_nonneg _
  have rng : ∀ {Z : DD ℝ}, (Z = ⟨0, 0⟩ ∨ (1 / 2 ^ 257 ≤ |Z.hi| ∧ |Z.hi| ≤ 2 ^ 381)) →
      |Z.hi| ≤ 2 ^ 390 ∧ (|Z.hi| = 0 ∨ 1 / 2 ^ 257 ≤ |Z.hi|) := fun {Z} h => by
    rcases h with h | h
    · rw [h]; simp
    · exact ⟨h.2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)), .inr h.1⟩
  obtain ⟨y₁, y₂⟩ := rng hY
  obtain ⟨x₁, x₂⟩ := rng hX
  rw [← Ah] at y₁ y₂
  rw [← Ch] at x₁ x₂
  have y₂' : A.hi = 0 ∨ 1 / 2 ^ 260 ≤ A.hi := y₂.imp id (fun h => le_trans (pow_le_pow' (by norm_num)) h)
  have x₂' : C.hi = 0 ∨ 1 / 2 ^ 260 ≤ C.hi := x₂.imp id (fun h => le_trans (pow_le_pow' (by norm_num)) h)
  -- the octant's result, then its sign
  have fin : ∀ {R : DD ℝ} {θ : ℝ}, R.Ok → |R.val - θ| ≤ angleBound full → atan2R Y.val X.val = s * θ →
      (Machine.ddTimesSign R s).Ok ∧ |(Machine.ddTimesSign R s).val - atan2R Y.val X.val| ≤ angleBound full :=
    fun {R θ} hR hθ he => by
      obtain ⟨-, -, p₃⟩ := timesSign_parts (x := R) hs
      refine ⟨timesSign_ok hs hR, ?_⟩
      rw [p₃, he, ← mul_sub, abs_mul, sa, one_mul]; exact hθ
  have q : ∀ {n d : DD ℝ}, 0 ≤ n.hi → n.hi ≤ d.hi → 0 < d.hi →
      0 ≤ b.rnd (n.hi / d.hi) ∧ b.rnd (n.hi / d.hi) ≤ 1 ∧ |b.rnd (n.hi / d.hi) - n.hi / d.hi| ≤ U * (n.hi / d.hi) + η :=
    fun {n d} h₀ h₁ h₂ => by
      refine ⟨b.rnd_nonneg (div_nonneg h₀ h₂.le), ?_, ?_⟩
      · calc b.rnd (n.hi / d.hi) ≤ b.rnd 1 := b.rnd_mono (by rw [div_le_one h₂]; exact h₁)
          _ = 1 := b.rnd_eq isDouble_one
      · have := b.rnd_err (n.hi / d.hi); rwa [abs_of_nonneg (div_nonneg h₀ h₂.le)] at this
  by_cases sw : C.hi < A.hi
  · simp only [sw, ite_true]
    have d₀ : 0 < A.hi := by linarith
    rw [ite_eq_right d₀.ne']
    have d₁ : 1 / 2 ^ 258 ≤ A.hi := by
      rcases y₂ with h | h
      · linarith
      · exact le_trans (pow_le_pow' (by norm_num)) h
    obtain ⟨q₀, q₁, q₂⟩ := q C₀ sw.le d₀
    have K := ddOctant_err b full (oct := 2 * (if X.hi < 0 then 1 else 0) + 1) Co Ao C₀ sw.le d₁ y₁ x₂' q₀ q₁ q₂
      (by split_ifs <;> norm_num)
    refine fin K.1 K.2 ?_
    have yv : Y.val ≠ 0 := by
      intro h0; have := oY.hi_le; rw [h0, abs_zero, mul_zero] at this; rw [Ah] at d₀; linarith [abs_nonneg Y.hi]
    rw [atan2R_swapOct yv, sY]
    simp only [hi_neg_iff oX, Cv, Av]
  · simp only [sw, ite_false]
    push Not at sw
    by_cases dz : C.hi = 0
    · rw [ite_eq_left dz]
      have az : A.hi = 0 := by linarith
      have yv : Y.val = 0 := DD.val_eq_zero oY (by rw [Ah] at az; exact abs_eq_zero.1 az)
      have xv : X.val = 0 := DD.val_eq_zero oX (by rw [Ch] at dz; exact abs_eq_zero.1 dz)
      refine ⟨⟨isDouble_zero, isDouble_zero, by simp⟩, ?_⟩
      rw [yv, xv]
      have : atan2R 0 0 = 0 := by simp [atan2R]
      rw [this]; simp [DD.val, angleBound_nonneg full]
    · rw [ite_eq_right dz]
      have d₀ : 0 < C.hi := lt_of_le_of_ne C₀ (Ne.symm dz)
      have d₁ : 1 / 2 ^ 258 ≤ C.hi := by
        rcases x₂ with h | h
        · exact absurd h dz
        · exact le_trans (pow_le_pow' (by norm_num)) h
      obtain ⟨q₀, q₁, q₂⟩ := q A₀ sw d₀
      have K := ddOctant_err b full (oct := 2 * (if X.hi < 0 then 1 else 0) + 0) Ao Co A₀ sw d₁ x₁ y₂' q₀ q₁ q₂
        (by split_ifs <;> norm_num)
      refine fin K.1 K.2 ?_
      have xv : X.val ≠ 0 := by
        intro h0; have := oX.hi_le; rw [h0, abs_zero, mul_zero] at this; rw [Ch] at d₀; linarith [abs_nonneg X.hi]
      rw [atan2R_noswap xv, sY]
      simp only [hi_neg_iff oX, Cv, Av]

noncomputable def ddAtan2Value (b : Build) (y x : ℚ) (ry rx : DdReading) (full : Bool) : DD ℝ :=
  b.ddAtan2 full (b.ddRead y ry) (b.ddRead x rx)
/-- `atan2_err()` plus `dd_input_rel<InY> + dd_input_rel<InX>`. -/
noncomputable def ddAtan2Bound (b : Build) (size : DdAtanSize) (ry rx : DdReading) (full : Bool) : ℝ :=
  b.rnd (size.Angle full + ((ry.rel + rx.rel : ℚ) : ℝ))

/-- **atan2 on the double-double tier**, for y and x each 0 or from 2^-256 to 2^380 in magnitude. -/
theorem ddAtan2_result (b : Build) (size : DdAtanSize) {y x : ℚ} (y₀ : y = 0 ∨ 1 / 2 ^ 256 ≤ |(y : ℝ)|)
    (y₁ : |(y : ℝ)| ≤ 2 ^ 380) (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 2 ^ 380) {ry rx : DdReading}
    (hy : ry.Fits y) (hx : rx.Fits x) (full : Bool) :
    DdResult (ddAtan2Value b y x ry rx full) (ddAtan2Bound b size ry rx full) (atan2R y x) := by
  have U₀ := U_pos; have hη := η_pos; have hU := U_val
  obtain ⟨oY, rY, -⟩ := ddRead_near b hy
  obtain ⟨oX, rX, -⟩ := ddRead_near b hx
  obtain ⟨k₁, k₂⟩ := ddAtan2_err b full oY oX (ddRead_range b hy y₀ y₁) (ddRead_range b hx x₀ x₁)
  obtain ⟨g₁, g₂, g₃⟩ := size.ge full
  set Y := b.ddRead (y : ℝ) ry
  set X := b.ddRead (x : ℝ) rx
  have rel : ∀ rd : DdReading, 0 ≤ ((rd.rel : ℚ) : ℝ) ∧ ((rd.rel : ℚ) : ℝ) ≤ 1 / 2 ^ 100 := fun rd => by
    rcases rd.rel_cases with h | h
    · rw [h]; simp
    · rw [h]; norm_num
  obtain ⟨ay₀, ay₁⟩ := rel ry
  obtain ⟨ax₀, ax₁⟩ := rel rx
  -- each reading relative to its value
  have to_val : ∀ {Z : DD ℝ} {z : ℝ} {α : ℝ}, Z.Ok → 0 ≤ α → |Z.val - z| ≤ α * |Z.hi| →
      |Z.val - z| ≤ (α * (1 + 2 * U)) * |Z.val| := fun {Z z α} o a h => by
    have := o.hi_le
    calc _ ≤ α * |Z.hi| := h
      _ ≤ α * ((1 + 2 * U) * |Z.val|) := by gcongr
      _ = _ := by ring
  have m := atan2_move (to_val oY ay₀ rY) (to_val oX ax₀ rX) (by positivity) (by rw [hU]; norm_num at ay₁ ⊢; nlinarith)
    (by positivity) (by rw [hU]; norm_num at ax₁ ⊢; nlinarith)
  have B₀ : 0 ≤ size.Angle full + ((ry.rel + rx.rel : ℚ) : ℝ) := by push_cast; linarith
  have Bl := rnd_ge b B₀
  refine ⟨.inl k₁, b.rnd_nonneg B₀, ?_⟩
  change |(b.ddAtan2 full Y X).val - atan2R y x| ≤ 1.2 * b.rnd (size.Angle full + ((ry.rel + rx.rel : ℚ) : ℝ))
  calc _ = |((b.ddAtan2 full Y X).val - atan2R Y.val X.val) + (atan2R Y.val X.val - atan2R y x)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ angleBound full + 0.51 * (((ry.rel : ℚ) : ℝ) * (1 + 2 * U) + ((rx.rel : ℚ) : ℝ) * (1 + 2 * U)) := add_le_add k₂ m
    _ ≤ _ := by
      have h₁ : η ≤ 1 / 2 ^ 130 := η_tiny.trans (pow_le_pow' (by norm_num))
      have : (1 / 2 ^ 130 : ℝ) ≤ 1e-3 * (1 / 2 ^ 120) := by norm_num
      push_cast at Bl ⊢
      rw [hU] at Bl ⊢
      linarith

end Libq
