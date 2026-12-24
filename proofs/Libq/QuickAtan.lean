module

public import Libq.AtanDDRes
public import Libq.QuickTrig

/-!
# The quick kernel of atan

`quick_atan_value` (include/q/math/detail/dd.hpp) of a double x: |x| against 1 as n/d with one of them 1, one quotient
with its residual, and the sum of the two parts as it is. In every build the value lies within `3·10^-22`.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- c = j/64: what the sum with 1.5·2^46 leaves at its end. -/
def quickAtanStep (q0 : α) : α := b.rnd (b.rnd (q0 + 105553116266496) - 105553116266496)
/-- u/v = (n − c·d)·side/(d + c·n) as th + tl. -/
def quickAtanT (n d c side : α) : DD α :=
  let u := b.rnd (-c * d + n) * side
  let vh := b.rnd (c * n + d)
  let vl := b.rnd (c * n + b.rnd (d - vh))
  let w := b.rnd (1 / vh)
  let th := b.rnd (u * w)
  ⟨th, b.rnd (b.rnd (-th * vl + b.rnd (-th * vh + u)) * w)⟩
/-- The angle `base` + atan t. -/
def quickAngle (t base : DD α) : DD α :=
  let z := b.rnd (t.hi * t.hi)
  let T := b.rnd (-b.rnd (t.hi * z) * b.horner b.leanAtanCoef z 4 1 + t.lo)
  let s := b.fastTwoSum base.hi t.hi
  ⟨s.hi, b.rnd (T + b.rnd (s.lo + base.lo))⟩
/-- `quick_atan_value`. -/
def quickAtan (x : α) : DD α :=
  let a := |x|
  let n := min a 1
  let d := max a 1
  let c := b.quickAtanStep (b.rnd (n / d))
  ddTimesSign (b.quickAngle (b.quickAtanT n d c (if 1 < a then -1 else 1))
    (b.angleTable (if 1 < a then 1 else 0) (b.nint (c * 64)).toNat)) (if x < 0 then -1 else 1)

end Machine

/-! ## The step -/

/-- c is a multiple of 1/64 within 1/128 of the quotient, exactly so far. -/
theorem quickAtanStep_near (b : Build) {q : ℝ} (q₀ : 0 ≤ q) (q₁ : q ≤ 1) :
    ∃ j : ℕ, j ≤ 64 ∧ b.quickAtanStep q = (j : ℝ) / 64 ∧ |(j : ℝ) / 64 - q| ≤ 1 / 128 := by
  -- the nearest multiple of 1/64 is a double next to the sum
  have near := abs_le.1 (abs_sub_round (q * 64))
  set i := _root_.round (q * 64) with hi
  have i₁ : |i + 6755399441055744| ≤ 2 ^ 53 := by
    have a₁ : (i : ℝ) ≤ 65 := by linarith
    have a₂ : -1 ≤ (i : ℝ) := by linarith
    have a₃ : i ≤ 65 := by exact_mod_cast a₁
    have a₄ : -1 ≤ i := by exact_mod_cast a₂
    rw [abs_le]; constructor <;> omega
  have d := isDouble_of_le i₁ (by norm_num : (-1074 : ℤ) ≤ -6)
  have e₆ : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  rw [e₆] at d
  have n₂ : |b.rnd (q + 105553116266496) - (q + 105553116266496)| ≤ 1 / 128 := by
    refine (b.rnd_nearest (q + 105553116266496) _ d).trans ?_
    rw [abs_le]; push_cast; constructor <;> linarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, b.rnd (q + 105553116266496) = m / 64 := by
    have big : (2 : ℝ) ^ ((-6 : ℤ) + 52) ≤ |b.rnd (q + 105553116266496)| := by
      refine le_trans ?_ (le_abs_self _)
      have := (abs_le.1 n₂).1
      norm_num; linarith
    obtain ⟨m, h⟩ := (b.rnd_double _).multiple_of big
    exact ⟨m, by rw [h, e₆]; ring⟩
  rw [hm] at n₂
  obtain ⟨a₁, a₂⟩ := abs_le.1 n₂
  have b₁ : (m : ℝ) - 6755399441055744 < 65 := by linarith
  have b₂ : -1 < (m : ℝ) - 6755399441055744 := by linarith
  have b₃ : m - 6755399441055744 < 65 := by exact_mod_cast b₁
  have b₄ : -1 < m - 6755399441055744 := by exact_mod_cast b₂
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 6755399441055744 by omega)
  have mj : (m : ℝ) = j + 6755399441055744 := by
    have : m = j + 6755399441055744 := by omega
    rw [this]; push_cast; ring
  refine ⟨j, by omega, ?_, ?_⟩
  · unfold Machine.quickAtanStep
    rw [hm, mj, show ((j : ℝ) + 6755399441055744) / 64 - 105553116266496 = ((j : ℤ) : ℝ) * 2 ^ (-6 : ℤ) by rw [e₆]; push_cast; ring,
      b.rnd_eq (isDouble_of_le (by rw [abs_le]; constructor <;> omega) (by norm_num)), e₆]
    push_cast; ring
  · rw [mj] at n₂
    rw [show (j : ℝ) / 64 - q = ((j : ℝ) + 6755399441055744) / 64 - (q + 105553116266496) by ring]
    exact n₂

/-- The numerator is a double. -/
theorem quickAtan_num {n d : ℝ} (hn : IsDouble n) (hd : IsDouble d) (n₀ : 0 ≤ n) (h : (d = 1 ∧ n ≤ 1) ∨ (n = 1 ∧ 1 ≤ d))
    {j : ℕ} {q : ℝ} (hq : |q - n / d| ≤ U) (hq' : d = 1 → q = n) (hj : |(j : ℝ) / 64 - q| ≤ 1 / 128) :
    IsDouble (-((j : ℝ) / 64) * d + n) ∧ |-((j : ℝ) / 64) * d + n| ≤ 0.0078126 * d := by
  have hU := U_val
  have d₀ : 0 < d := by rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith
  have size : |-((j : ℝ) / 64) * d + n| ≤ (1 / 128 + U) * d := by
    have e : -((j : ℝ) / 64) * d + n = -(((j : ℝ) / 64 - q) + (q - n / d)) * d := by field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_pos d₀]
    gcongr
    exact (abs_add_le _ _).trans (add_le_add hj hq)
  refine ⟨?_, size.trans (by rw [hU]; gcongr; norm_num)⟩
  rcases Nat.eq_zero_or_pos j with rfl | j₀
  · simpa using hn
  have j₁ : (1 : ℝ) ≤ j := by exact_mod_cast j₀
  have cm : Mult (-6) ((j : ℝ) / 64) := ⟨j, by norm_num; ring⟩
  rcases h with ⟨rfl, n₁⟩ | ⟨rfl, d₁⟩
  · -- n − c, n at least 1/128
    rw [hq' rfl] at hj
    have n₂ : 1 / 128 ≤ n := by have := (abs_le.1 hj).2; linarith
    have nm : Mult (-59) n := hn.multiple_of (by rw [abs_of_nonneg n₀]; norm_num; linarith)
    have := (cm.mono (by norm_num : (-59 : ℤ) ≤ -6)).neg.add nm
    rw [mul_one]
    refine this.double (by norm_num) ?_
    rw [show -((j : ℝ) / 64) + n = -((j : ℝ) / 64 - n) by ring, abs_neg]
    exact hj.trans (by norm_num)
  · -- 1 − c·d
    obtain ⟨t, t₁, t₂, t₃⟩ := Build.spacing d (by linarith)
    rw [abs_of_pos d₀] at t₂ t₃
    have dl : d ≤ 130 := by
      have := (abs_le.1 hj).2; have := (abs_le.1 hq).2
      have : 1 / 130 ≤ 1 / d := by rw [hU] at *; linarith
      rwa [div_le_div_iff_of_pos_left one_pos (by norm_num) d₀] at this
    have t₄ : t ≤ 6 := by
      by_contra hc
      rcases t₃ with h' | h'
      · have : (2 : ℝ) ^ (7 : ℤ) ≤ 2 ^ t := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at this h'; linarith
      · omega
    have t₅ : -60 ≤ t := by
      by_contra hc
      have : (2 : ℝ) ^ t ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this t₂; linarith
    have dm : Mult t d := hd.multiple_of (by
      rw [abs_of_pos d₀, zpow_add₀ (by norm_num), mul_comm]
      rcases t₃ with h' | h'
      · exact_mod_cast h'
      · omega)
    have one : Mult (-6 + t) 1 := (isDouble_one.multiple_of (t := -52) (by norm_num)).imp (fun _ h => h) |> fun h => by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 6 - t := ⟨(6 - t).toNat, by omega⟩
      refine ⟨2 ^ k, ?_⟩
      push_cast
      rw [← zpow_natCast, hk, ← zpow_add₀ (by norm_num)]; norm_num
    have m := (cm.mul dm).neg.add one
    rw [← neg_mul] at m
    refine m.double (by omega) (size.trans ?_)
    have : (2 : ℝ) ^ (-6 + t) = 1 / 64 * 2 ^ t := by rw [zpow_add₀ (by norm_num)]; norm_num
    rw [this]
    have p : (0 : ℝ) < 2 ^ t := by positivity
    calc (1 / 128 + U) * d ≤ (1 / 128 + U) * (2 ^ 53 * 2 ^ t) := by have := U_pos; gcongr
      _ ≤ _ := by rw [hU]; nlinarith

/-- **The quotient**: within 10^-30 of u/v, its low part 2.9·10^-18 at most. -/
theorem quickAtanT_err (b : Build) {n d c side : ℝ} (hs : side = 1 ∨ side = -1) (hu : IsDouble (-c * d + n)) (hd : IsDouble d)
    (c₀ : 0 ≤ c) (c₁ : c ≤ 1) (n₀ : 0 ≤ n) (nd : n ≤ d) (d₁ : 1 ≤ d) (d₂ : d ≤ 2 ^ 381) (hu' : |-c * d + n| ≤ 0.0078126 * d) :
    |(b.quickAtanT n d c side).hi| ≤ 0.007813 ∧ |(b.quickAtanT n d c side).lo| ≤ 2.9e-18
      ∧ |(b.quickAtanT n d c side).val - (-c * d + n) * side / (d + c * n)| ≤ 1e-30 := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  obtain ⟨sa, -⟩ := side_cases hs
  set V := d + c * n with hV
  have cn : 0 ≤ c * n := by positivity
  have cn' : c * n ≤ d := (mul_le_mul c₁ nd n₀ zero_le_one).trans (by rw [one_mul])
  have V₁ : d ≤ V := by linarith
  have V₀ : 0 < V := by linarith
  -- the least double is nothing against v
  have ηV : η * V ≤ 1e-60 := by
    have V₂ : V ≤ 2 ^ (382 : ℤ) := by
      have : (2 : ℝ) ^ (382 : ℤ) = 2 * 2 ^ 381 := by
        rw [show (382 : ℤ) = 1 + (381 : ℕ) by norm_num, zpow_add₀ (by norm_num), zpow_one, zpow_natCast]
      rw [this]
      calc V ≤ d + d := by rw [hV]; gcongr
        _ = 2 * d := by ring
        _ ≤ _ := by gcongr
    calc η * V ≤ η * 2 ^ (382 : ℤ) := by gcongr
      _ = 2 ^ (-693 : ℤ) := by unfold η; rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 2 ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  clear d₂
  have ηb : η ≤ 1e-60 := le_trans (le_mul_of_one_le_right hη.le (d₁.trans V₁)) ηV
  unfold Machine.quickAtanT
  dsimp only
  rw [b.rnd_eq hu]
  set u := (-c * d + n) * side with hu₁
  have u₁ : |u| ≤ 0.0078126 * V := by
    rw [hu₁, abs_mul, sa, mul_one]; exact hu'.trans (by gcongr)
  -- v in two parts
  have vh₁ := b.rnd_err (c * n + d)
  rw [show c * n + d = V by rw [hV]; ring] at vh₁ ⊢
  set vh := b.rnd V with hvh
  rw [abs_of_pos V₀] at vh₁
  have vh₂ : d ≤ vh := by rw [← b.rnd_eq hd]; exact b.rnd_mono V₁
  have two : IsDouble (2 * d) := by have := hd.mul_zpow (k := 1) (by norm_num); rwa [zpow_one, mul_comm] at this
  have vh₃ : vh ≤ 2 * d := by rw [← b.rnd_eq two]; exact b.rnd_mono (by linarith)
  have ex : IsDouble (d - vh) := hd.sub_of_le (b.rnd_double _)
    (by rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith)
  rw [b.rnd_eq ex, show c * n + (d - vh) = V - vh by rw [hV]; ring]
  have vl₁ := b.rnd_err (V - vh)
  set vl := b.rnd (V - vh)
  rw [abs_sub_comm V vh] at vl₁
  have vl₂ := abs_sub_abs_le_abs_sub vl (V - vh)
  rw [abs_sub_comm V vh] at vl₂
  have vh₄ : 0 < vh := by linarith
  have ηV' : η ≤ 1e-60 * V := ηb.trans (le_mul_of_one_le_right (by norm_num) (d₁.trans V₁))
  have vhV := abs_le.1 vh₁
  -- the reciprocal
  have w₁ : |b.rnd (1 / vh) * V - 1| ≤ 2.0001 * U := by
    have r := b.rnd_err (1 / vh)
    rw [abs_of_pos (show (0 : ℝ) < 1 / vh by positivity)] at r
    have r' : |(b.rnd (1 / vh) - 1 / vh) * vh| ≤ U + η * vh := by
      rw [abs_mul, abs_of_pos vh₄]
      calc _ ≤ (U * (1 / vh) + η) * vh := by gcongr
        _ = _ := by field_simp
    have e : b.rnd (1 / vh) * vh - 1 = (b.rnd (1 / vh) - 1 / vh) * vh := by field_simp
    have ηvh : η * vh ≤ 1.0001 * 1e-60 := by
      have : η * vh ≤ η * (1.0001 * V) := by gcongr; rw [hU] at vhV; linarith
      linarith
    have k : |b.rnd (1 / vh) * vh - 1| ≤ 1.00001 * U := by rw [e]; rw [hU] at *; linarith
    have wv := abs_sub_abs_le_abs_sub (b.rnd (1 / vh) * vh) 1
    rw [abs_one, abs_mul, abs_of_pos vh₄] at wv
    have sp : |b.rnd (1 / vh) * (V - vh)| ≤ 1.00002 * U := by
      have h₁ : |V - vh| ≤ 1.00001 * U * vh := by
        rw [abs_sub_comm]; rw [hU] at *; linarith
      rw [abs_mul]
      calc _ ≤ |b.rnd (1 / vh)| * (1.00001 * U * vh) := by gcongr
        _ = 1.00001 * U * (|b.rnd (1 / vh)| * vh) := by ring
        _ ≤ 1.00001 * U * (1 + 1.00001 * U) := by gcongr; linarith
        _ ≤ _ := by rw [hU]; norm_num
    have e₂ : b.rnd (1 / vh) * V - 1 = (b.rnd (1 / vh) * vh - 1) + b.rnd (1 / vh) * (V - vh) := by ring
    rw [e₂]
    exact (abs_add_le _ _).trans (by linarith)
  set w := b.rnd (1 / vh)
  have wV := abs_sub_abs_le_abs_sub (w * V) 1
  rw [abs_one] at wV
  have w₂ : |w * V| ≤ 1.0001 := by rw [hU] at *; linarith
  -- a double times w, against V
  have times : ∀ y k : ℝ, |y| ≤ k * V → 0 ≤ k → k ≤ 1 → |b.rnd (y * w) * V - y| ≤ 3.0002 * U * (k * V) + 1e-60 * V := fun y k hy k₀ k₁ => by
    have r := b.rnd_err (y * w)
    have e : b.rnd (y * w) * V - y = (b.rnd (y * w) - y * w) * V + y * (w * V - 1) := by ring
    have h₁ : |(b.rnd (y * w) - y * w) * V| ≤ U * |y| * 1.0001 + η * V := by
      rw [abs_mul, abs_of_pos V₀]
      calc _ ≤ (U * |y * w| + η) * V := by gcongr
        _ = U * |y| * (|w| * V) + η * V := by rw [abs_mul]; ring
        _ ≤ _ := by
          have h' : |w| * V ≤ 1.0001 := by rw [abs_mul, abs_of_pos V₀] at w₂; exact w₂
          have := mul_le_mul_of_nonneg_left h' (mul_nonneg U₀.le (abs_nonneg y))
          linarith
    have h₂ : |y * (w * V - 1)| ≤ |y| * (2.0001 * U) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left w₁ (abs_nonneg _)
    have h₃ : η * V ≤ 1e-60 * V := by gcongr
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : U * |y| ≤ U * (k * V) := by gcongr
    linarith
  have th₁ := times u 0.0078126 u₁ (by norm_num) (by norm_num)
  set th := b.rnd (u * w)
  have th₂ : |th * V| ≤ 0.00781261 * V := by have := abs_sub_abs_le_abs_sub (th * V) u; rw [hU] at *; linarith
  have th₃ : |th| ≤ 0.00781261 := by
    rw [abs_mul, abs_of_pos V₀] at th₂; exact le_of_mul_le_mul_right th₂ V₀
  -- the residual
  have r₁ := b.rnd_err (-th * vh + u)
  have h₁ : |-th * vh + u| ≤ 0.0313 * U * V := by
    have e : -th * vh + u = -(th * V - u) - th * (vh - V) := by ring
    have : |th * (vh - V)| ≤ 0.00781261 * (U * V + η) := by rw [abs_mul]; gcongr
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_neg]; rw [hU] at *; linarith
  set e₁ := b.rnd (-th * vh + u)
  have vl₃ : |vl| ≤ 1.0001 * U * V := by rw [hU] at *; linarith
  have h₂ : |-th * vl| ≤ 0.00781261 * (1.0001 * U * V) := by rw [abs_mul, abs_neg]; gcongr
  have r₂ := b.rnd_err (-th * vl + e₁)
  have h₃ := abs_add_le (-th * vl) e₁
  have h₄ := abs_sub_abs_le_abs_sub e₁ (-th * vh + u)
  set e₂ := b.rnd (-th * vl + e₁)
  have h₅ := abs_sub_abs_le_abs_sub e₂ (-th * vl + e₁)
  have h₈ : |th * (vl - (V - vh))| ≤ 0.00781261 * (U * |vh - V| + η) := by rw [abs_mul]; gcongr
  have h₆ : |e₂| ≤ 0.0235 * U * V := by
    have e : e₂ = (e₂ - (-th * vl + e₁)) + (e₁ - (-th * vh + u)) - (th * V - u) - th * (vl - (V - vh)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [hU] at *; linarith
  have tl₁ := times e₂ (0.0235 * U) h₆ (by positivity) (by rw [hU]; norm_num)
  set tl := b.rnd (e₂ * w)
  have h₇ : |tl * V| ≤ 0.0236 * U * V := by
    have := abs_sub_abs_le_abs_sub (tl * V) e₂
    rw [hU] at *; linarith
  refine ⟨th₃.trans (by norm_num), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos V₀] at h₇
    have := le_of_mul_le_mul_right h₇ V₀
    rw [hU] at this; linarith
  · change |th + tl - u / V| ≤ _
    have e : (th + tl - u / V) * V = (tl * V - e₂) + (e₂ - (-th * vl + e₁)) + (e₁ - (-th * vh + u)) - th * (vl - (V - vh)) := by
      field_simp; ring
    have total : |(th + tl - u / V) * V| ≤ 1e-30 * V := by
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
      rw [hU] at *; linarith
    rw [abs_mul, abs_of_pos V₀] at total
    exact le_of_mul_le_mul_right total V₀

/-! ## The angle -/

set_option maxHeartbeats 1000000 in
/-- The tail th·z·P(z) with four terms against th − atan th. -/
theorem quickAtanTail_err (b : Build) {th : ℝ} (h : |th| ≤ 0.007813) :
    |b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1 - (th - arctan th)| ≤ 7.2e-23
      ∧ |b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1| ≤ 1.59e-7 := by
  have U₀ := U_pos; have hη := η_pos
  have hU := U_val
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  have tt : |th * th| ≤ ((tLean ^ 2 : ℚ) : ℝ) := by
    rw [tLean_val, abs_mul, ← sq]; gcongr; norm_num; linarith
  have z₂ : |b.rnd (th * th) - th * th| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * ((tLean ^ 2 : ℚ) : ℝ) := by
    have r := b.rnd_err (th * th)
    have tt' := tt
    rw [tLean_val] at tt' ⊢
    rw [show ((10001 / 10000 * u : ℚ) : ℝ) = 10001 / 10000 * U by rw [Rat.cast_mul, u_cast]; norm_num]
    have : U * |th * th| ≤ U * (7813 / 1000000) ^ 2 := by gcongr
    rw [hU] at *; linarith
  have hR : (0 : ℚ) ≤ tLean ^ 2 := by positivity
  obtain ⟨g₁, g₂⟩ := horner_err b (c := b.leanAtanCoef) (a := leanA) (e := fun k => coefErr (2 * k + 1)) hR
    (by unfold u; norm_num) (fun k => coefErr_nonneg _) tt z₂ 4 1 (fun i hi => leanAtanCoef_err b (by omega))
  have v : (hornerBound leanA (fun k => coefErr (2 * k + 1)) (tLean ^ 2) (10001 / 10000 * u) 4 1).1 ≤ 333347 / 1000000
      ∧ (hornerBound leanA (fun k => coefErr (2 * k + 1)) (tLean ^ 2) (10001 / 10000 * u) 4 1).2 ≤ 666720 / 1000000 * u := by
    decide +kernel
  have w₁ := (Rat.cast_le (K := ℝ)).2 v.1
  have w₂ := (Rat.cast_le (K := ℝ)).2 v.2
  rw [Rat.cast_mul, u_cast] at w₂
  push_cast at w₁ w₂
  set g := b.horner b.leanAtanCoef (b.rnd (th * th)) 4 1
  set G := polyFrom (fun k => ((leanA k : ℚ) : ℝ)) (th * th) 4 1 with hG
  have G₁ : |G| ≤ 0.333347 := (g₁.trans w₁).trans (by norm_num)
  have gG : |g - G| ≤ 0.66672 * U := (g₂.trans w₂).trans (by norm_num)
  have g₃ : |g| ≤ 0.333348 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at gG; linarith
  set zh := b.rnd (th * th)
  have t₀ := abs_nonneg th
  have th2 : |th * th| ≤ 0.000061044 := (abs_mul_le h h).trans (by norm_num)
  have z₃ : |zh - th * th| ≤ U * |th * th| + η := b.rnd_err (th * th)
  have r₁ := b.rnd_err (th * zh)
  set rp := b.rnd (th * zh)
  have T₃ : |th * (th * th)| ≤ 4.7694e-7 := (abs_mul_le h th2).trans (by norm_num)
  have c₁ : |th * zh - th * (th * th)| ≤ 0.007813 * (U * 0.000061044 + η) := by
    rw [← mul_sub]
    exact abs_mul_le h (z₃.trans (by gcongr))
  have c₂ := abs_sub_abs_le_abs_sub (th * zh) (th * (th * th))
  have rp₁ : |rp - th * (th * th)| ≤ 9.5393e-7 * U := by
    have := abs_sub_le rp (th * zh) (th * (th * th))
    have e : η ≤ 1e-20 * U := ηs.trans (by rw [hU]; norm_num)
    rw [hU] at *; linarith
  have S : th * (th * th) * G = th - atanSum 5 th := by
    rw [hG, polyFrom_eq]
    norm_num [atanSum, Finset.sum_range_succ, leanA]; ring
  have tail := abs_arctan_sub_atanSum 5 th
  have tail' : |th| ^ (2 * 5 + 1) / (2 * 5 + 1) ≤ 6.1e-25 := by
    calc |th| ^ (2 * 5 + 1) / (2 * 5 + 1) ≤ (0.007813 : ℝ) ^ (2 * 5 + 1) / (2 * 5 + 1) := by gcongr
      _ ≤ _ := by norm_num
  push_cast at tail
  have rp₂ := abs_sub_abs_le_abs_sub rp (th * (th * th))
  refine ⟨?_, (abs_mul_le (show |rp| ≤ 4.7695e-7 by rw [hU] at rp₁; linarith) g₃).trans (by norm_num)⟩
  have split : rp * g - (th - arctan th) = (rp - th * (th * th)) * g + th * (th * th) * (g - G) + (arctan th - atanSum 5 th) := by
    linear_combination S
  rw [split]
  have m₁ := abs_mul_le rp₁ g₃
  have m₂ := abs_mul_le T₃ gG
  have m₃ := tail.trans tail'
  calc _ ≤ |(rp - th * (th * th)) * g| + |th * (th * th) * (g - G)| + |arctan th - atanSum 5 th| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [hU] at m₁ m₂; linarith

/-- **The angle**: base + atan t, for a base of 0 or past atan(1/64). -/
theorem quickAngle_err (b : Build) {t base : DD ℝ} {B : ℝ} (hb : base.Near B (3.2 / 2 ^ 105)) (B₁ : |B| ≤ 3.1416)
    (hz : base = ⟨0, 0⟩ ∨ 0.0156 ≤ B) (dt : IsDouble t.hi) (t₁ : |t.hi| ≤ 0.007813) (t₂ : |t.lo| ≤ 2.9e-18) :
    IsDouble (b.quickAngle t base).hi ∧ IsDouble (b.quickAngle t base).lo ∧ |(b.quickAngle t base).lo| ≤ 1.6e-7
      ∧ |(b.quickAngle t base).val - (B + arctan t.val)| ≤ 3.1e-22 := by
  have U₀ := U_pos; have hη := η_pos
  have hU := U_val
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  obtain ⟨T₁, T₂⟩ := quickAtanTail_err b t₁
  have shift := arctan_shift (a := t.hi) (e := t.lo) (by linarith) (by linarith)
  rw [show t.hi + t.lo = t.val from rfl] at shift
  have sq₁ : |t.lo| * (|t.hi| + |t.lo|) ^ 2 ≤ 2.9e-18 * 0.0078131 ^ 2 := by
    have := abs_nonneg t.hi; have := abs_nonneg t.lo
    gcongr; linarith
  unfold Machine.quickAngle
  dsimp only
  set rp := b.rnd (t.hi * b.rnd (t.hi * t.hi))
  set g := b.horner b.leanAtanCoef (b.rnd (t.hi * t.hi)) 4 1
  have f := b.rnd_err (-rp * g + t.lo)
  have f₁ := abs_add_le (-rp * g) t.lo
  rw [neg_mul, abs_neg] at f₁
  rw [neg_mul] at f ⊢
  set T := b.rnd (-(rp * g) + t.lo)
  have f₂ := abs_sub_abs_le_abs_sub T (-(rp * g) + t.lo)
  have b₁ : |base.hi| ≤ 3.142 := (hb.hi_le B₁).trans (by norm_num)
  have b₂ : |base.lo| ≤ 3.142 * U := hb.ok.small.trans (by rw [mul_comm]; gcongr)
  have lead : Leads base.hi t.hi := by
    rcases hz with e | h
    · exact .inr (.inl (by rw [e]))
    · have := hb.le_hi (L := 0.0156) (h.trans (le_abs_self _))
      exact .inl (by norm_num at this ⊢; linarith)
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hb.ok.hi dt lead
  have s₄ := s₁.small
  have s₅ := s₁.hi_le
  rw [s₂] at s₅
  have s₆ := abs_add_le base.hi t.hi
  set s := b.fastTwoSum base.hi t.hi
  have sl : |s.lo| ≤ 3.151 * U := by rw [hU] at *; linarith
  have o₁ := b.rnd_err (s.lo + base.lo)
  have o₂ := abs_add_le s.lo base.lo
  set L := b.rnd (s.lo + base.lo)
  have o₃ := abs_sub_abs_le_abs_sub L (s.lo + base.lo)
  have q₁ := b.rnd_err (T + L)
  have q₂ := abs_add_le T L
  have q₃ := abs_sub_abs_le_abs_sub (b.rnd (T + L)) (T + L)
  refine ⟨s₁.hi, b.rnd_double _, ?_, ?_⟩
  · change |b.rnd (T + L)| ≤ _
    rw [hU] at *; linarith
  · have e : (⟨s.hi, b.rnd (T + L)⟩ : DD ℝ).val - (B + arctan t.val) = (b.rnd (T + L) - (T + L)) + (L - (s.lo + base.lo))
        + (T - (-(rp * g) + t.lo)) - (rp * g - (t.hi - arctan t.hi)) + (base.val - B) - (arctan t.val - arctan t.hi - t.lo) := by
      unfold DD.val at *; linear_combination s₂
    rw [e]
    have tri : ∀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ, |c₁ + c₂ + c₃ - c₄ + c₅ - c₆| ≤ |c₁| + |c₂| + |c₃| + |c₄| + |c₅| + |c₆| :=
      fun c₁ c₂ c₃ c₄ c₅ c₆ => by
        rw [abs_le]
        constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄, le_abs_self c₅,
          le_abs_self c₆, neg_le_abs c₁, neg_le_abs c₂, neg_le_abs c₃, neg_le_abs c₄, neg_le_abs c₅, neg_le_abs c₆]
    refine (tri _ _ _ _ _ _).trans ?_
    have h₁ : |base.val - B| ≤ 1e-31 := hb.err.trans (by norm_num)
    rw [hU] at *; norm_num at sq₁ shift ⊢; linarith

/-! ## The kernel -/

/-- **The quick kernel**, in every build: two doubles, the second one small, and their sum's error. -/
theorem quickAtan_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 380) :
    IsDouble (b.quickAtan x).hi ∧ IsDouble (b.quickAtan x).lo ∧ |(b.quickAtan x).lo| ≤ 1.6e-7
      ∧ |(b.quickAtan x).val - arctan x| ≤ 3.2e-22 := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  set a := |x| with ha
  have a₀ : 0 ≤ a := abs_nonneg x
  have da : IsDouble a := hx.abs
  -- n/d, one of them 1
  set n := min a 1 with hn
  set d := max a 1 with hd
  have shape : (d = 1 ∧ n ≤ 1) ∨ (n = 1 ∧ 1 ≤ d) := by
    rcases le_total a 1 with h | h
    · exact .inl ⟨max_eq_right h, min_le_right _ _⟩
    · exact .inr ⟨min_eq_right h, le_max_right _ _⟩
  have dn : IsDouble n := by rcases min_choice a 1 with h | h <;> rw [hn, h] <;> [exact da; exact isDouble_one]
  have dd : IsDouble d := by rcases max_choice a 1 with h | h <;> rw [hd, h] <;> [exact da; exact isDouble_one]
  have n₀ : 0 ≤ n := le_min a₀ zero_le_one
  have d₁ : 1 ≤ d := le_max_right _ _
  have nd : n ≤ d := (min_le_right _ _).trans d₁
  have d₂ : d ≤ 2 ^ 381 := max_le (hx'.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (one_le_pow₀ (by norm_num))
  have d₀ : 0 < d := by linarith
  have r₀ : 0 ≤ n / d := by positivity
  have r₁ : n / d ≤ 1 := by rwa [div_le_one d₀]
  -- its rounding
  have q₀ : 0 ≤ b.rnd (n / d) := b.rnd_nonneg r₀
  have q₁ : b.rnd (n / d) ≤ 1 := by rw [← b.rnd_eq isDouble_one]; exact b.rnd_mono r₁
  obtain ⟨j, j₁, step, near⟩ := quickAtanStep_near b q₀ q₁
  set q := b.rnd (n / d) with hq
  have qn : d = 1 → q = n := fun h => by rw [hq, h, div_one, b.rnd_eq dn]
  have qr : |q - n / d| ≤ U := by
    rcases shape with ⟨h, -⟩ | ⟨h, -⟩
    · rw [qn h, h, div_one, sub_self, abs_zero]; exact U_pos.le
    · rcases le_or_gt (2 ^ (-1022 : ℤ)) (n / d) with k | k
      · have := b.rnd_err_normal (x := n / d) (by rwa [abs_of_nonneg r₀])
        rw [abs_of_nonneg r₀] at this
        exact this.trans (by have := U_pos; nlinarith)
      · have := b.rnd_err (n / d)
        rw [abs_of_nonneg r₀] at this
        have k' : n / d ≤ 1 / 2 := k.le.trans (by
          calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = _ := by norm_num)
        rw [hU] at *; norm_num at ηs; linarith
  obtain ⟨u₁, u₂⟩ := quickAtan_num dn dd n₀ shape qr qn near
  set side : ℝ := if 1 < a then -1 else 1 with hside
  have hs : side = 1 ∨ side = -1 := by rw [hside]; split_ifs <;> simp
  have c₀ : (0 : ℝ) ≤ (j : ℝ) / 64 := by positivity
  have c₁ : (j : ℝ) / 64 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast j₁
  obtain ⟨t₁, t₂, t₃⟩ := quickAtanT_err b hs u₁ dd c₀ c₁ n₀ nd d₁ d₂ u₂
  set t := b.quickAtanT n d ((j : ℝ) / 64) side
  -- the table's angle
  set oct : ℕ := if 1 < a then 1 else 0 with ho
  have tab := angleTable_near b (oct := oct) (j := j) j₁
  have bounds := angleVal_bounds (oct := oct) (j := j) j₁
  have zero : b.angleTable oct j = ⟨0, 0⟩ ∨ 0.0156 ≤ angleVal oct j := by
    by_cases h : oct ≠ 0 ∨ j ≠ 0
    · exact .inr (angleVal_ge (by rw [ho]; split_ifs <;> norm_num) j₁ h)
    · push Not at h
      rw [h.1, h.2]; exact .inl (angleTable_zero b)
  have dt : IsDouble t.hi := b.rnd_double _
  obtain ⟨o₁, o₂, o₃, o₄⟩ := quickAngle_err b tab (by rw [abs_of_nonneg bounds.1]; exact bounds.2) zero dt t₁ t₂
  -- the angle of a
  set c := (j : ℝ) / 64 with hc
  have V₀ : 0 < d + c * n := by positivity
  have T : arctan (n / d) = arctan c + arctan ((-c * d + n) / (d + c * n)) := by
    have e : (n / d - c) / (1 + n / d * c) = (-c * d + n) / (d + c * n) := by field_simp; ring
    have h := arctan_add (x := c) (y := (-c * d + n) / (d + c * n)) (by
      rw [← mul_div_assoc, div_lt_one V₀]
      nlinarith [mul_nonneg c₀ c₀, mul_nonneg (mul_nonneg c₀ c₀) d₀.le])
    rw [h]; congr 1
    have w : (1 : ℝ) - c * ((-c * d + n) / (d + c * n)) = (1 + c * c) * d / (d + c * n) := by field_simp; ring
    have w' : c + (-c * d + n) / (d + c * n) = (1 + c * c) * n / (d + c * n) := by field_simp; ring
    have p : 0 < 1 + c * c := by positivity
    rw [w, w']; field_simp
  have angle : arctan a = angleVal oct j + arctan ((-c * d + n) * side / (d + c * n)) := by
    unfold angleVal
    dsimp only
    by_cases h : 1 < a
    · have h₁ : n = 1 := min_eq_right h.le
      have h₂ : d = a := max_eq_left h.le
      rw [ho, hside, ite_eq_left h, ite_eq_left h, ite_eq_right (by norm_num), ite_eq_left rfl]
      have inv := arctan_inv_of_pos (x := a) (by linarith)
      rw [h₁, h₂, one_div] at T
      rw [show (-c * d + n) * (-1) / (d + c * n) = -((-c * a + 1) / (a + c * 1)) by rw [h₁, h₂]; ring, arctan_neg]
      linarith
    · have h₁ : n = a := min_eq_left (not_lt.1 h)
      have h₂ : d = 1 := max_eq_right (not_lt.1 h)
      rw [ho, hside, ite_eq_right h, ite_eq_right h, ite_eq_left rfl, mul_one]
      rw [h₁, h₂, div_one] at T
      rw [h₁, h₂]; exact T
  have move := arctan_lip t.val ((-c * d + n) * side / (d + c * n))
  -- and of x
  have res : b.quickAtan x = Machine.ddTimesSign (b.quickAngle t (b.angleTable oct j)) (if x < 0 then -1 else 1) := by
    unfold Machine.quickAtan
    dsimp only
    have nj : (b.nint (c * 64)).toNat = j := by
      have e : c * 64 = ((j : ℤ) : ℝ) := by rw [hc]; push_cast; ring
      have := b.nint_near (((j : ℤ) : ℝ))
      rw [e]
      rw [← Int.cast_sub, ← Int.cast_abs] at this
      have : |(j : ℤ) - b.nint ((j : ℤ) : ℝ)| < 1 := by
        have : ((|(j : ℤ) - b.nint ((j : ℤ) : ℝ)| : ℤ) : ℝ) < 1 := by linarith
        exact_mod_cast this
      have := Int.abs_lt_one_iff.1 this
      omega
    rw [← ha, ← hn, ← hd, ← hq, step, nj]
  set v := b.quickAngle t (b.angleTable oct j)
  have near' : |v.val - arctan a| ≤ 3.2e-22 := by
    have := abs_add_le (v.val - (angleVal oct j + arctan t.val)) (arctan t.val - arctan ((-c * d + n) * side / (d + c * n)))
    rw [show v.val - (angleVal oct j + arctan t.val) + (arctan t.val - arctan ((-c * d + n) * side / (d + c * n)))
      = v.val - arctan a by rw [angle]; ring] at this
    linarith
  rw [res]
  unfold Machine.ddTimesSign
  by_cases h : x < 0
  · rw [ite_eq_left h]
    dsimp only
    have xa : x = -a := by rw [ha, abs_of_neg h]; ring
    refine ⟨by rw [mul_neg_one]; exact o₁.neg, by rw [mul_neg_one]; exact o₂.neg, by rw [mul_neg_one, abs_neg]; exact o₃, ?_⟩
    rw [xa, arctan_neg]
    change |v.hi * -1 + v.lo * -1 - -arctan a| ≤ _
    rw [show v.hi * -1 + v.lo * -1 - -arctan a = -(v.val - arctan a) by unfold DD.val; ring, abs_neg]
    exact near'
  · rw [ite_eq_right h]
    dsimp only
    have xa : x = a := by rw [ha, abs_of_nonneg (not_lt.1 h)]
    refine ⟨by rw [mul_one]; exact o₁, by rw [mul_one]; exact o₂, by rw [mul_one]; exact o₃, ?_⟩
    rw [xa]
    change |v.hi * 1 + v.lo * 1 - arctan a| ≤ _
    rw [mul_one, mul_one]
    exact near'

end Libq
