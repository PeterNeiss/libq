module

public import Libq.CbrtDD

/-!
# The full kernel of cbrt

`full::cbrt_value` (include/q/math/detail/dd.hpp): one Newton step from the lean kernel's high part y. The residual y³ − x
cancels down to the last bits, where the double-double sum keeps its low parts.
-/

@[expose] public section

namespace Libq
open Real

/-- The high part of a double-double sum whose high parts cancel. -/
theorem ddAdd_hi_cancel (b : Build) {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (h₁ : |x.hi + y.hi| ≤ |x.hi|) (h₂ : |x.hi + y.hi| ≤ |y.hi|) :
    |(b.ddAdd x y).hi - (x.val + y.val)|
      ≤ 1.001 * (U * |x.val + y.val|) + 1.01 * (U * U) * (|x.hi| + |y.hi|) + 5 * (U * U * |x.hi + y.hi|) + 8 * η := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  have Uv : U ≤ 1.2e-16 := by rw [hU]; norm_num
  obtain ⟨-, s₂, s₃⟩ := b.twoSum_spec hx.hi hy.hi
  have d : IsDouble (x.hi + y.hi) := by
    rw [← sub_neg_eq_add] at h₁ h₂ ⊢; exact hx.hi.sub_of_le hy.hi.neg h₁ (by rwa [abs_neg])
  have hi : (b.twoSum x.hi y.hi).hi = x.hi + y.hi := by rw [s₃, b.rnd_eq d]
  have lo : (b.twoSum x.hi y.hi).lo = 0 := by unfold DD.val at s₂; linarith
  obtain ⟨t₁, t₂, t₃⟩ := b.twoSum_spec hx.lo hy.lo
  have t₂' : (b.twoSum x.lo y.lo).hi + (b.twoSum x.lo y.lo).lo = x.lo + y.lo := t₂
  have tl := t₁.small
  have th := t₁.hi_le
  rw [t₂] at th
  unfold Machine.ddAdd
  dsimp only
  rw [hi, lo, zero_add, b.rnd_eq t₁.hi]
  set D := x.hi + y.hi
  set t := b.twoSum x.lo y.lo
  unfold Machine.fastTwoSum
  dsimp only
  have e₁ := b.rnd_err (D + t.hi)
  set h := b.rnd (D + t.hi)
  have e₂ := b.rnd_err (h - D)
  set r := b.rnd (h - D)
  have e₃ := b.rnd_err (t.hi - r)
  set l := b.rnd (t.hi - r)
  have e₄ := b.rnd_err (l + t.lo)
  set w := b.rnd (l + t.lo)
  have e₅ := b.rnd_err (h + w)
  set H := b.rnd (h + w)
  have σ : x.val + y.val = D + (t.hi + t.lo) := by rw [t₂']; unfold DD.val; ring
  have lows : |x.lo + y.lo| ≤ U * (|x.hi| + |y.hi|) := (abs_add_le _ _).trans (by linarith [hx.small, hy.small])
  have M₀ : 0 ≤ |x.hi| + |y.hi| := by positivity
  have T₁ : |t.hi| ≤ 1.0001 * (U * (|x.hi| + |y.hi|)) := by
    have : U * |x.lo + y.lo| ≤ 1.2e-16 * |x.lo + y.lo| := by gcongr
    have := abs_nonneg (x.lo + y.lo)
    linarith
  set M := |x.hi| + |y.hi|
  have UM : U * (U * M) ≤ 1.2e-16 * (U * M) := by gcongr
  have UM₀ : 0 ≤ U * M := by positivity
  have UD₀ : 0 ≤ U * |D| := by positivity
  have Th₀ : 0 ≤ U * |t.hi| := by positivity
  have Tl₀ : 0 ≤ U * |t.lo| := by positivity
  have UUD₀ : 0 ≤ U * (U * |D|) := by positivity
  have UUM₀ : 0 ≤ U * (U * M) := by positivity
  have a₁ := abs_add_le D t.hi
  have U₁ : U * |D + t.hi| ≤ U * |D| + U * |t.hi| := by rw [← mul_add]; gcongr
  have U₂ : U * |t.hi| ≤ U * (1.0001 * (U * M)) := by gcongr
  have z : |h - D| ≤ |t.hi| + |h - (D + t.hi)| := by
    calc |h - D| = |t.hi + (h - (D + t.hi))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have g : |t.hi - r| ≤ |h - (D + t.hi)| + |r - (h - D)| := by
    calc |t.hi - r| = |-(h - (D + t.hi)) - (r - (h - D))| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by rw [abs_neg])
  have UUD : U * (U * |D|) ≤ 1.2e-16 * (U * |D|) := by gcongr
  have Uη : U * η ≤ 0.001 * η := by gcongr; linarith
  have U₃ : U * |h - D| ≤ U * (|t.hi| + (U * |D| + U * |t.hi| + η)) := by gcongr; linarith
  have U₄ : U * (U * |t.hi|) ≤ 1.2e-16 * (U * |t.hi|) := by gcongr
  have g' : |t.hi - r| ≤ 1.0001 * (U * |D|) + 2.0001 * (U * |t.hi|) + 3 * η := by linarith
  have U₅ : U * |t.hi - r| ≤ U * (1.0001 * (U * |D|) + 2.0001 * (U * |t.hi|) + 3 * η) := by gcongr
  have lb : |l| ≤ 1.0002 * (U * |D|) + 2.001 * (U * |t.hi|) + 5 * η := by
    calc |l| = |(t.hi - r) + (l - (t.hi - r))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have U₆ : U * |t.lo| ≤ U * (U * |t.hi|) := by gcongr
  have a₂ := abs_add_le l t.lo
  have U₇ : U * |l + t.lo| ≤ U * (1.0002 * (U * |D|) + 2.001 * (U * |t.hi|) + 5 * η) + U * |t.lo| := by
    rw [← mul_add]; gcongr; linarith
  -- h + w against the sum
  have near : |h + w - (x.val + y.val)| ≤ 1.0005 * (U * (U * M)) + 3.1 * (U * (U * |D|)) + 4 * η := by
    have e : h + w - (x.val + y.val) = (w - (l + t.lo)) + (l - (t.hi - r)) - (r - (h - D)) := by rw [σ]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have U₈ : U * |h + w| ≤ U * (|x.val + y.val| + |h + w - (x.val + y.val)|) := by
    gcongr
    calc |h + w| = |(x.val + y.val) + (h + w - (x.val + y.val))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have U₉ : U * |h + w - (x.val + y.val)| ≤ 1.2e-16 * |h + w - (x.val + y.val)| := by gcongr
  have sv := mul_nonneg U₀.le (abs_nonneg (x.val + y.val))
  calc |H - (x.val + y.val)| = |(H - (h + w)) + (h + w - (x.val + y.val))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

theorem isDouble_ulp {x : ℝ} (h : IsDouble x) (hx : 2 ^ (-950 : ℤ) ≤ |x|) : IsDouble (U * |x|) := by
  obtain ⟨M, t, hM, -, rfl⟩ := h
  have e : U * |(M : ℝ) * 2 ^ t| = ((|M| : ℤ) : ℝ) * 2 ^ (t - 53) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ t), Int.cast_abs, zpow_sub₀ (by norm_num), U_val]; norm_num; ring
  rw [e]
  refine ⟨|M|, t - 53, by rwa [abs_abs], ?_, rfl⟩
  by_contra hc
  push Not at hc
  have b₂ : |(M : ℝ)| ≤ 2 ^ (53 : ℤ) := by exact_mod_cast hM.le
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ t)] at hx
  have : |(M : ℝ)| * 2 ^ t ≤ 2 ^ (53 : ℤ) * 2 ^ (-1022 : ℤ) := by
    gcongr
    · norm_num
    · omega
  rw [← zpow_add₀ (by norm_num)] at this
  have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hx.trans this)
  omega

/-- A product whose rounding is far from the least doubles is a double-double. -/
theorem twoProd_ok (b : Build) {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) (h : 2 ^ (-900 : ℤ) ≤ |x * y|) :
    (b.twoProd x y).Ok := by
  obtain ⟨p₁, p₂, -, p₄, -⟩ := b.twoProd_spec hx hy
  refine ⟨p₁, p₂, ?_⟩
  have r := b.rnd_err_result (x := x * y) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h)
  have big : 2 ^ (-950 : ℤ) ≤ |b.rnd (x * y)| := by
    have n := b.rnd_err_normal (x := x * y) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h)
    have t : |x * y| ≤ |b.rnd (x * y)| + |b.rnd (x * y) - x * y| := by
      calc |x * y| = |b.rnd (x * y) - (b.rnd (x * y) - x * y)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have e : (2 : ℝ) ^ (-950 : ℤ) ≤ 2 ^ (-1 : ℤ) * 2 ^ (-900 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have e' : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [e'] at e
    have := abs_nonneg (x * y)
    rw [U_val] at n; linarith
  have d := isDouble_ulp (b.rnd_double (x * y)) big
  change |b.rnd (x * y - b.rnd (x * y))| ≤ U * |b.rnd (x * y)|
  rw [abs_le] at r ⊢
  constructor
  · have := b.rnd_mono r.1; rwa [b.rnd_neg, b.rnd_eq d] at this
  · have := b.rnd_mono r.2; rwa [b.rnd_eq d] at this

set_option maxHeartbeats 2000000 in
/-- **`full::cbrt_value`** within 7·U² of ∛x, relatively. -/
theorem fullCbrt_err (b : Build) {x : DD ℝ} (o : x.Ok) (h₀ : 2 ^ (-700 : ℤ) ≤ |x.hi|) (h₁ : |x.hi| ≤ 2 ^ (700 : ℤ)) :
    (b.fullCbrt x).Ok ∧ |(b.fullCbrt x).val - cbrt x.val| ≤ 7 * (U * U) * |(b.fullCbrt x).hi|
      ∧ 2 ^ (-301 : ℤ) ≤ |(b.fullCbrt x).hi| := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  have Uv : U ≤ 1.2e-16 := by rw [hU]; norm_num
  have a₀ : 0 < |x.hi| := lt_of_lt_of_le (by positivity) h₀
  obtain ⟨l₁, l₂, l₃⟩ := leanCbrt_err b o h₀ h₁
  unfold Machine.fullCbrt
  rw [ite_eq_right (abs_pos.1 a₀)]
  dsimp only
  have yd := l₁.hi
  -- y against the root, c
  have yc : |(b.leanCbrt x).hi - cbrt x.val| ≤ 1.0012 * (U * |cbrt x.val|) := by
    have n := l₁.hi_near
    have v := l₁.val_le
    have hi := l₁.hi_le
    set Y := b.leanCbrt x
    set c := cbrt x.val
    have c₁ : |Y.val| ≤ |c| + |Y.val - c| := by
      calc |Y.val| = |c + (Y.val - c)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have c₀ := abs_nonneg c
    have h₀ := abs_nonneg Y.hi
    have v₀ := abs_nonneg Y.val
    have p₁ : U * |Y.hi| ≤ 1.2e-16 * |Y.hi| := by gcongr
    have p₂ : U * |Y.val| ≤ 1.2e-16 * |Y.val| := by gcongr
    have hc : |Y.hi| ≤ 1.000001 * |c| := by linarith
    have vc : |Y.val| ≤ 1.000001 * |c| := by linarith
    have q₁ : U * |Y.hi| ≤ U * (1.000001 * |c|) := by gcongr
    have q₂ : U * |Y.val| ≤ U * (1.000001 * |c|) := by gcongr
    have : 0 ≤ U * |c| := by positivity
    calc |Y.hi - c| = |(Y.hi - Y.val) + (Y.val - c)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  set y := (b.leanCbrt x).hi
  set c := cbrt x.val with hc
  have cc : c ^ 3 = x.val := cbrt_cube _
  have c₀ := abs_nonneg c
  have Uc : U * |c| ≤ 1.2e-16 * |c| := by gcongr
  have yc₁ : |y| ≤ 1.000001 * |c| := by
    have : |y| ≤ |c| + |y - c| := by
      calc |y| = |c + (y - c)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith
  have yc₂ : 0.999999 * |c| ≤ |y| := by
    have : |c| ≤ |y| + |y - c| := by
      calc |c| = |y - (y - c)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith
  have y₀ : 0 < |y| := lt_of_lt_of_le (by positivity) l₃
  have cp : 0 < |c| := by linarith
  -- nothing here comes near the least doubles
  have ηc : ∀ k : ℕ, k ≤ 3 → η ≤ 1e-9 * (U * U * |c| ^ k) := fun k hk => by
    have c₁ : (2 : ℝ) ^ (-301 : ℤ) ≤ |c| := by
      have e : (2 : ℝ) ^ (-300 : ℤ) = 2 ^ (-301 : ℤ) * 2 := by
        rw [show (-300 : ℤ) = -301 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
      have p : (0 : ℝ) < 2 ^ (-301 : ℤ) := by positivity
      rw [e] at l₃; linarith
    have c₂ : (2 : ℝ) ^ (-903 : ℤ) ≤ |c| ^ k := by
      calc (2 : ℝ) ^ (-903 : ℤ) ≤ 2 ^ (-301 * (k : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = (2 ^ (-301 : ℤ)) ^ k := by rw [zpow_mul, zpow_natCast]
        _ ≤ _ := by gcongr
    have c₃ : (2 : ℝ) ^ (-137 : ℤ) ≤ 1e-9 * (U * U) := by rw [hU]; norm_num
    calc η ≤ 2 ^ (-137 : ℤ) * 2 ^ (-903 : ℤ) := by
          unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 1e-9 * (U * U) * |c| ^ k := by gcongr
      _ = _ := by ring
  -- y³ as a double-double
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := b.twoProd_spec yd yd
  set s := b.twoProd y y
  have yy : |y * y| = |y| ^ 2 := by rw [abs_mul, sq]
  rw [yy] at q₄ q₅
  have y₂ : |y| ^ 2 ≤ 1.000003 * |c| ^ 2 := by
    calc |y| ^ 2 ≤ (1.000001 * |c|) ^ 2 := by gcongr
      _ = 1.000002000001 * |c| ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  have y₂' : 0.999997 * |c| ^ 2 ≤ |y| ^ 2 := by
    calc _ ≤ 0.999998000001 * |c| ^ 2 := by gcongr; norm_num
      _ = (0.999999 * |c|) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have C₂ : 0 < |c| ^ 2 := by positivity
  have C₃ : 0 < |c| ^ 3 := by positivity
  have η₂ := ηc 2 (by norm_num)
  have η₃ := ηc 3 (by norm_num)
  have Uy₂ : U * |y| ^ 2 ≤ 1.2e-16 * |y| ^ 2 := by gcongr
  have UUc₂ : U * U * |c| ^ 2 ≤ 1e-30 * |c| ^ 2 := by gcongr; rw [hU]; norm_num
  have so : s.Ok := twoProd_ok b yd yd (by
    rw [yy]
    calc (2 : ℝ) ^ (-900 : ℤ) ≤ (2 ^ (-300 : ℤ)) ^ 2 := by
          rw [← zpow_natCast, ← zpow_mul]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by gcongr)
  obtain ⟨m₁, m₂⟩ := b.ddMulOne_err so yd
  set m := b.ddMulOne s y
  have UUC : 0 < U * U * |c| ^ 3 := by positivity
  have UC : 0 < U * |c| ^ 3 := by positivity
  have sh : |s.hi| ≤ 1.00001 * |c| ^ 2 := by
    calc |s.hi| = |y * y + (s.hi - y * y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [yy]; linarith
  have m₃ : |m.val - y ^ 3| ≤ 3.012 * (U * U * |c| ^ 3) := by
    have a₁ : |s.hi| * |y| ≤ 1.00001 * |c| ^ 2 * (1.000001 * |c|) := by gcongr
    have a₂ : U * U * (|s.hi| * |y|) ≤ U * U * (1.00001 * |c| ^ 2 * (1.000001 * |c|)) := by gcongr
    have a₃ : U * U * (1.00001 * |c| ^ 2 * (1.000001 * |c|)) = 1.00001100001 * (U * U * |c| ^ 3) := by ring
    have a₄ : |(s.val - y * y) * y| ≤ 0.001 * (U * U * |c| ^ 3) := by
      rw [abs_mul]
      calc _ ≤ 1e-9 * (U * U * |c| ^ 2) * (1.000001 * |c|) := by gcongr; exact q₃.trans η₂
        _ = 1.000001e-9 * (U * U * |c| ^ 3) := by ring
        _ ≤ _ := by gcongr; norm_num
    calc |m.val - y ^ 3| = |(m.val - s.val * y) + (s.val - y * y) * y| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the residual
  set K := y ^ 3 - x.val with hK
  have K₁ : |K| ≤ 3.0037 * (U * |c| ^ 3) := by
    have e : K = (y - c) * (y ^ 2 + y * c + c ^ 2) := by rw [hK, ← cc]; ring
    have t : |y ^ 2 + y * c + c ^ 2| ≤ 3.00001 * |c| ^ 2 := by
      have h₁ := abs_add_le (y ^ 2 + y * c) (c ^ 2)
      have h₂ := abs_add_le (y ^ 2) (y * c)
      rw [abs_pow] at h₁ h₂
      have h₃ : |y * c| ≤ 1.000001 * |c| ^ 2 := by
        rw [abs_mul]; calc _ ≤ 1.000001 * |c| * |c| := by gcongr
                         _ = _ := by ring
      linarith
    rw [e, abs_mul]
    calc _ ≤ 1.0012 * (U * |c|) * (3.00001 * |c| ^ 2) := by gcongr
      _ = 3.003610012 * (U * |c| ^ 3) := by ring
      _ ≤ _ := by gcongr; norm_num
  have UUC' : U * U * |c| ^ 3 ≤ 1.2e-16 * (U * |c| ^ 3) := by rw [mul_assoc]; gcongr
  have UC' : U * |c| ^ 3 ≤ 1.2e-16 * |c| ^ 3 := by gcongr
  have xv : |x.val| = |c| ^ 3 := by rw [← cc, abs_pow]
  have mv : |m.val - x.val| ≤ 3.0038 * (U * |c| ^ 3) := by
    calc |m.val - x.val| = |(m.val - y ^ 3) + K| := by rw [hK]; congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have mh := m₁.hi_near
  have xh := o.hi_near
  rw [xv] at xh
  have mvv : |m.val| ≤ 1.0001 * |c| ^ 3 := by
    calc |m.val| = |x.val + (m.val - x.val)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [xv]; linarith
  have Um : U * |m.val| ≤ U * (1.0001 * |c| ^ 3) := by gcongr
  have D₁ : |m.hi + -x.hi| ≤ 5.01 * (U * |c| ^ 3) := by
    calc _ = |(m.hi - m.val) + (m.val - x.val) - (x.hi - x.val)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have xhl : 0.999 * |c| ^ 3 ≤ |x.hi| ∧ |x.hi| ≤ 1.0001 * |c| ^ 3 := by
    have a := abs_le.1 ((abs_abs_sub_abs_le_abs_sub x.hi x.val).trans xh)
    rw [xv] at a; constructor <;> linarith [a.1, a.2]
  have mhl : 0.998 * |c| ^ 3 ≤ |m.hi| ∧ |m.hi| ≤ 1.0002 * |c| ^ 3 := by
    have a := abs_le.1 (abs_abs_sub_abs_le_abs_sub m.hi x.hi)
    rw [sub_eq_add_neg m.hi] at a
    constructor <;> linarith [a.1, a.2, xhl.1, xhl.2]
  have can := ddAdd_hi_cancel b m₁ o.neg (by change |m.hi + -x.hi| ≤ _; linarith [mhl.1])
    (by change |m.hi + -x.hi| ≤ |-x.hi|; rw [abs_neg]; linarith [xhl.1])
  change |(b.ddAdd m (Machine.ddNeg x)).hi - (m.val + (Machine.ddNeg x).val)| ≤ 1.001 * (U * |m.val + (Machine.ddNeg x).val|)
    + 1.01 * (U * U) * (|m.hi| + |-x.hi|) + 5 * (U * U * |m.hi + -x.hi|) + 8 * η at can
  have nv : (Machine.ddNeg x).val = -x.val := by unfold Machine.ddNeg DD.val; ring
  rw [nv, ← sub_eq_add_neg, abs_neg] at can
  set E := (b.ddAdd m (Machine.ddNeg x)).hi
  have EK : |E - K| ≤ 8.1 * (U * U * |c| ^ 3) := by
    have a₁ : U * |m.val - x.val| ≤ U * (3.0038 * (U * |c| ^ 3)) := by gcongr
    have a₂ : U * U * (|m.hi| + |x.hi|) ≤ U * U * (1.0002 * |c| ^ 3 + 1.0001 * |c| ^ 3) := by
      gcongr; exacts [mhl.2, xhl.2]
    have a₃ : U * U * |m.hi + -x.hi| ≤ U * U * (5.01 * (U * |c| ^ 3)) := by gcongr
    have a₄ : U * U * (U * |c| ^ 3) ≤ 1.2e-16 * (U * U * |c| ^ 3) := by
      have : U * U * (U * |c| ^ 3) = U * (U * U * |c| ^ 3) := by ring
      rw [this]; gcongr
    calc |E - K| = |(E - (m.val - x.val)) + (m.val - y ^ 3)| := by rw [hK]; congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the divisor and the quotient
  have e₁ := b.rnd_err (3 * y)
  set d₁ := b.rnd (3 * y)
  have e₂ := b.rnd_err (d₁ * y)
  set d := b.rnd (d₁ * y)
  have η₁ : η * |y| ≤ 1e-8 * (U * U * |c| ^ 2) := by
    calc _ ≤ 1e-9 * (U * U * |c| ^ 1) * (1.000001 * |c|) := by gcongr; exact ηc 1 (by norm_num)
      _ = 1.000001e-9 * (U * U * |c| ^ 2) := by ring
      _ ≤ _ := by gcongr; norm_num
  have Uc₂ : 0 < U * |c| ^ 2 := by positivity
  have UUc₃ : U * U * |c| ^ 2 ≤ 1.2e-16 * (U * |c| ^ 2) := by rw [mul_assoc]; gcongr
  have Uc₃ : U * |c| ^ 2 ≤ 1.2e-16 * |c| ^ 2 := by gcongr
  have f₁ : |(d₁ - 3 * y) * y| ≤ 3.00002 * (U * |c| ^ 2) := by
    rw [abs_mul] at e₁ ⊢
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e₁
    calc _ ≤ (U * (3 * |y|) + η) * |y| := by gcongr
      _ = 3 * (U * |y| ^ 2) + η * |y| := by ring
      _ ≤ 3 * (U * (1.000003 * |c| ^ 2)) + 1e-8 * (U * U * |c| ^ 2) := by gcongr
      _ ≤ _ := by linarith
  have f₂ : |d₁ * y| ≤ 3.0001 * |c| ^ 2 := by
    calc |d₁ * y| = |3 * (y * y) + (d₁ - 3 * y) * y| := by congr 1; ring
      _ ≤ |3 * (y * y)| + _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul 3, yy, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have f₃ : |d - 3 * y ^ 2| ≤ 6.0003 * (U * |c| ^ 2) := by
    have : U * |d₁ * y| ≤ U * (3.0001 * |c| ^ 2) := by gcongr
    calc |d - 3 * y ^ 2| = |(d - d₁ * y) + (d₁ - 3 * y) * y| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have ysq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have d₂ : 2.9999 * |c| ^ 2 ≤ d := by have := (abs_le.1 f₃).1; rw [ysq] at this; linarith
  have d₀ : 0 < d := by linarith
  have y₃ : 0 < 3 * y ^ 2 := by rw [ysq]; positivity
  have Ec : |E| ≤ 3.00371 * (U * |c| ^ 3) := by
    calc |E| = |K + (E - K)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- each piece over c
  have over : ∀ {z k : ℝ}, 0 ≤ k → |z| ≤ k * |c| ^ 3 → |z / d| ≤ 0.33335 * k * |c| := fun {z k} hk hz => by
    rw [abs_div, abs_of_pos d₀, div_le_iff₀ d₀]
    calc |z| ≤ k * |c| ^ 3 := hz
      _ = 0.33335 * k * |c| * (|c| ^ 2 / 0.33335) := by field_simp
      _ ≤ _ := by gcongr; rw [div_le_iff₀ (by norm_num)]; linarith
  have g₁ : |-E / d| ≤ 1.0014 * (U * |c|) := by
    refine (over (z := -E) (k := 3.00371 * U) (by positivity) (by rw [abs_neg]; linarith)).trans ?_
    have : 0 < U * |c| := by positivity
    linarith
  have g₂ := b.rnd_err (-E / d)
  set q := b.rnd (-E / d)
  have g₃ : |(K - E) / d| ≤ 2.7002 * (U * U * |c|) := by
    refine (over (z := K - E) (k := 8.1 * (U * U)) (by positivity) (by rw [abs_sub_comm]; linarith)).trans ?_
    have : 0 < U * U * |c| := by positivity
    linarith
  have g₄ : |K * (d - 3 * y ^ 2) / (d * (3 * y ^ 2))| ≤ 2.0032 * (U * U * |c|) := by
    have a₁ : |K / d| ≤ 0.33335 * (3.0037 * U) * |c| := over (by positivity) (by linarith)
    have a₂ : |(d - 3 * y ^ 2) / (3 * y ^ 2)| ≤ 2.0002 * U := by
      rw [abs_div, abs_of_pos y₃, div_le_iff₀ y₃, ysq]
      have : U * (0.999997 * |c| ^ 2) ≤ U * |y| ^ 2 := by gcongr
      rw [ysq] at f₃; linarith
    have e : K * (d - 3 * y ^ 2) / (d * (3 * y ^ 2)) = K / d * ((d - 3 * y ^ 2) / (3 * y ^ 2)) := by
      rw [div_mul_div_comm]
    rw [e, abs_mul]
    calc _ ≤ 0.33335 * (3.0037 * U) * |c| * (2.0002 * U) := by gcongr
      _ = 2.002767046679 * (U * U * |c|) := by ring
      _ ≤ _ := by gcongr; norm_num
  have g₅ : |(y - c) ^ 2 * (2 * y + c) / (3 * y ^ 2)| ≤ 1.0026 * (U * U * |c|) := by
    rw [abs_div, abs_of_pos y₃, div_le_iff₀ y₃, abs_mul, abs_pow, ysq]
    have a₁ : |2 * y + c| ≤ 3.00001 * |c| := (abs_add_le _ _).trans (by rw [abs_mul, abs_two]; linarith)
    calc _ ≤ (1.0012 * (U * |c|)) ^ 2 * (3.00001 * |c|) := by gcongr
      _ = 3.0072143440144 * (U * U * |c|) * |c| ^ 2 := by ring
      _ ≤ 1.0026 * (U * U * |c|) * (3 * (0.999997 * |c| ^ 2)) := by
        have : 0 < U * U * |c| * |c| ^ 2 := by positivity
        linarith
      _ ≤ _ := by gcongr
  have q₆ : |q| ≤ 1.0015 * (U * |c|) := by
    have : U * |-E / d| ≤ 1.2e-16 * |-E / d| := by gcongr
    have η₁ := ηc 1 (by norm_num)
    rw [pow_one, mul_assoc] at η₁
    have : U * (U * |c|) ≤ 1.2e-16 * (U * |c|) := by gcongr
    have : 0 < U * |c| := by positivity
    calc |q| = |-E / d + (q - -E / d)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  obtain ⟨o₁, o₂, o₃⟩ := b.fastTwoSum_spec yd (b.rnd_double _ : IsDouble q) (Build.leads_of (by
    have := Build.slack_pos; linarith))
  have hh : 0.9999 * |c| ≤ |(b.fastTwoSum y q).hi| := by
    have n := o₁.hi_near
    have v := o₁.val_le
    rw [o₂] at n v
    have a : |y| ≤ |y + q| + |q| := by
      calc |y| = |(y + q) - q| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have : U * |(b.fastTwoSum y q).hi| ≤ 1.2e-16 * |(b.fastTwoSum y q).hi| := by gcongr
    linarith
  refine ⟨o₁, ?_, ?_⟩
  · rw [o₂]
    have yn : y ≠ 0 := abs_pos.1 y₀
    have e : y + q - c = (q - -E / d) + (K - E) / d + K * (d - 3 * y ^ 2) / (d * (3 * y ^ 2))
        + (y - c) ^ 2 * (2 * y + c) / (3 * y ^ 2) := by
      have : K = y ^ 3 - c ^ 3 := by rw [hK, cc]
      rw [this]; field_simp; ring
    rw [e]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    have r₁ : U * |-E / d| ≤ U * (1.0014 * (U * |c|)) := by gcongr
    have η₁ := ηc 1 (by norm_num)
    rw [pow_one] at η₁
    have r₂ : U * U * (0.9999 * |c|) ≤ U * U * |(b.fastTwoSum y q).hi| := by gcongr
    have : 0 < U * U * |c| := by positivity
    linarith
  · have e : (2 : ℝ) ^ (-300 : ℤ) = 2 ^ (-301 : ℤ) * 2 := by
      rw [show (-300 : ℤ) = -301 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    have p : (0 : ℝ) < 2 ^ (-301 : ℤ) := by positivity
    rw [e] at l₃; linarith

end Libq
