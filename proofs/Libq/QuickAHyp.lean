module

public import Libq.InvHyp
public import Libq.QuickLog

/-!
# The quick kernels of asinh, acosh and atanh

`quick_ahyp_value` and `quick_atanh_value` (include/q/math/detail/dd.hpp) of a double: the logarithm's argument as W·(1 + δ),
W a double and δ from one division, and `quick_log_of` of both. In every build the parts lie within `5·10^-21` of the value, their
roundings included; most of it is acosh next to 1.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- W and δ from the parts of x² ± 1: a = |x|, y the root of the high part. -/
def quickRootArg (a : α) (h : DD α) (pl : α) : DD α :=
  let y := b.root h.hi
  let r := b.rnd (b.rnd (h.hi - y * y) + b.rnd (h.lo + pl))
  let w := b.twoSum a y
  ⟨w.hi, b.rnd (b.rnd (w.lo * (2 * y) + r) / b.rnd (2 * y * w.hi + 1 / 2 ^ 1000))⟩
def quickAsinhArg (a : α) : DD α := b.quickRootArg a (b.twoSum (b.twoProd a a).hi 1) (b.twoProd a a).lo
def quickAcoshArg (a : α) : DD α := b.quickRootArg a (b.fastTwoSum (b.twoProd a a).hi (-1)) (b.twoProd a a).lo
/-- The same of (1 + x)/(1 − x). -/
def quickAtanhArg (x : α) : DD α :=
  let n := b.fastTwoSum 1 x
  let d := b.fastTwoSum 1 (-x)
  let q := b.rnd (n.hi / d.hi)
  ⟨q, b.rnd (b.rnd (b.rnd (n.hi - q * d.hi) + b.rnd (n.lo - q * d.lo)) / n.hi)⟩
end Machine

/-- With the sign s = ±1. -/
def QuickParts.signed {α : Type} [Mul α] (s : α) (v : QuickParts α) : QuickParts α := ⟨s * v.p, s * v.a, v.e, s * v.r⟩

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)
/-- `quick_ahyp_value` and `quick_atanh_value`, with the logarithm's table as an argument. -/
def quickAsinhWith (table : ℕ → DD α) (x : α) : QuickParts α :=
  let w := b.quickAsinhArg |x|
  (b.quickLogOfWith table w.hi w.lo).signed (if x < 0 then -1 else 1)
def quickAcoshWith (table : ℕ → DD α) (x : α) : QuickParts α :=
  let w := b.quickAcoshArg x
  b.quickLogOfWith table w.hi w.lo
def quickAtanhWith (table : ℕ → DD α) (x : α) : QuickParts α :=
  let w := b.quickAtanhArg x
  let v := b.quickLogOfWith table w.hi w.lo
  ⟨b.rnd (v.p / 2), b.rnd (v.a / 2), v.e, b.rnd (v.r / 2)⟩
def quickAsinhParts : α → QuickParts α := b.quickAsinhWith b.quickLogTable
def quickAcoshParts : α → QuickParts α := b.quickAcoshWith b.quickLogTable
def quickAtanhParts : α → QuickParts α := b.quickAtanhWith b.quickLogTable
end Machine

/-! ## The argument -/

theorem log_mul_one_add {W D : ℝ} (hW : 0 < W) (hD : |D| ≤ 1 / 10) : |log (W * (1 + D)) - (log W + D)| ≤ 1.12 * D ^ 2 := by
  obtain ⟨d₁, d₂⟩ := abs_le.1 hD
  have h := abs_log_sub_add_sum_range_le (x := -D) (by rw [abs_neg]; linarith) 1
  rw [abs_neg, sub_neg_eq_add] at h
  norm_num at h
  rw [log_mul hW.ne' (by linarith)]
  have e : log W + log (1 + D) - (log W + D) = -D + log (1 + D) := by ring
  rw [e]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := sq_nonneg D
  nlinarith

/-- A quotient whose denominator rounds, with a little added to it. -/
theorem ahyp_quot_err (b : Build) {n n₀ d₀ τ e q : ℝ} (hd : 2 ^ (-900 : ℤ) ≤ d₀) (τ₀ : 0 ≤ τ) (hτ : τ ≤ U * d₀ / 1000)
    (hn : |n - n₀| ≤ e * d₀) (hq : |n₀| ≤ q * d₀) :
    |b.rnd (n / b.rnd (d₀ + τ)) - n₀ / d₀| ≤ 1.01 * e + 2.02 * U * q + η := by
  have hU := U_val; have U₀ := U_pos
  have d₀p : 0 < d₀ := lt_of_lt_of_le (by positivity) hd
  have e₀ : 0 ≤ e := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hn) d₀p
  have q₀ : 0 ≤ q := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hq) d₀p
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |d₀ + τ| := by
    rw [abs_of_nonneg (by linarith)]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have r := b.rnd_err_normal big
  rw [abs_of_nonneg (by linarith : 0 ≤ d₀ + τ)] at r
  set d := b.rnd (d₀ + τ)
  have near : |d - d₀| ≤ 1.0011 * U * d₀ := by
    have h := abs_add_le (d - (d₀ + τ)) τ
    rw [show d - (d₀ + τ) + τ = d - d₀ by ring, abs_of_nonneg τ₀] at h
    have : U * τ ≤ U * (U * d₀ / 1000) := by gcongr
    have : U * (U * d₀ / 1000) ≤ 0.00001 * (U * d₀) := by
      rw [show U * (U * d₀ / 1000) = U / 1000 * (U * d₀) by ring]
      gcongr; rw [hU]; norm_num
    linarith
  obtain ⟨m₁, m₂⟩ := abs_le.1 near
  have dl : d₀ ≤ 1.00001 * d := by
    have : 1.0011 * U * d₀ ≤ 1e-9 * d₀ := by gcongr; rw [hU]; norm_num
    linarith
  have dp : 0 < d := by linarith
  have split : n / d - n₀ / d₀ = (n - n₀) / d - n₀ * (d - d₀) / (d₀ * d) := by field_simp; ring
  have h₁ : |(n - n₀) / d| ≤ 1.00001 * e := by
    rw [abs_div, abs_of_pos dp, div_le_iff₀ dp]
    calc _ ≤ e * d₀ := hn
      _ ≤ e * (1.00001 * d) := by gcongr
      _ = _ := by ring
  have h₂ : |n₀ * (d - d₀) / (d₀ * d)| ≤ 1.0012 * U * q := by
    rw [abs_div, abs_of_pos (by positivity : 0 < d₀ * d), div_le_iff₀ (by positivity)]
    refine (abs_mul_le hq near).trans ?_
    calc q * d₀ * (1.0011 * U * d₀) = 1.0011 * U * q * d₀ * d₀ := by ring
      _ ≤ 1.0011 * U * q * d₀ * (1.00001 * d) := by gcongr
      _ = 1.0011 * 1.00001 * (U * q * (d₀ * d)) := by ring
      _ ≤ 1.0012 * (U * q * (d₀ * d)) := by gcongr; norm_num
      _ = _ := by ring
  have h₃ : |n₀ / d₀| ≤ q := by rw [abs_div, abs_of_pos d₀p, div_le_iff₀ d₀p]; exact hq
  have h₄ : |n / d - n₀ / d₀| ≤ 1.00001 * e + 1.0012 * U * q := by rw [split]; exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  have h₅ := b.rnd_err (n / d)
  have h₆ := abs_sub_abs_le_abs_sub (n / d) (n₀ / d₀)
  have h₇ : U * |n / d| ≤ U * (q + (1.00001 * e + 1.0012 * U * q)) := by gcongr; linarith
  have h₈ := abs_add_le (b.rnd (n / d) - n / d) (n / d - n₀ / d₀)
  rw [sub_add_sub_cancel] at h₈
  have h₉ : U * (1.00001 * e) ≤ 1e-9 * e := by
    calc _ = U * 1.00001 * e := by ring
      _ ≤ _ := by gcongr; rw [hU]; norm_num
  have h₁₀ : U * (1.0012 * U * q) ≤ 1e-9 * (U * q) := by
    calc _ = U * 1.0012 * (U * q) := by ring
      _ ≤ _ := by gcongr; rw [hU]; norm_num
  have : 0 ≤ U * q := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **The root's argument**: with N = h + l and y the root of h rounded, `W` and `δ` give ln(√N + a). `Q` bounds what the
parts leave against y·W, and `E` the square that one step of Newton drops. -/
theorem quickRootArg_err (b : Build) {a N pl Q E : ℝ} {h : DD ℝ} (ha : IsDouble a) (hN : 0 < N)
    (base : |h.hi + (h.lo + pl) - N| ≤ 2 * η) (y₀ : 1 / 2 ^ 30 ≤ b.root h.hi) (w₁ : 1 ≤ b.rnd (a + b.root h.hi))
    (small : |h.hi - b.root h.hi * b.root h.hi| + |h.lo + pl| ≤ Q * (b.root h.hi * b.rnd (a + b.root h.hi))) (hQ : Q ≤ 1e-12)
    (E₀ : 0 ≤ E) (second : (|h.hi - b.root h.hi * b.root h.hi| + |h.lo + pl| + 2 * η) ^ 2
      ≤ E * (2 * b.root h.hi * b.root h.hi ^ 2 * b.rnd (a + b.root h.hi))) :
    let w := b.quickRootArg a h pl
    w.hi = b.rnd (a + b.root h.hi) ∧ |w.lo| ≤ 1.1 * Q + 1.1 * U + 1e-50
      ∧ |log w.hi + w.lo - log (√N + a)| ≤ E + 1.2 * (Q + 1.1 * U) ^ 2 + 1e-14 * Q + 5 * U ^ 2 + 1e-40 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  intro w
  have yd : IsDouble (b.root h.hi) := by rw [b.root_eq]; exact b.rnd_double _
  obtain ⟨o, v, e⟩ := b.twoSum_spec ha yd
  have ew : w = ⟨(b.twoSum a (b.root h.hi)).hi, b.rnd (b.rnd ((b.twoSum a (b.root h.hi)).lo * (2 * b.root h.hi)
    + b.rnd (b.rnd (h.hi - b.root h.hi * b.root h.hi) + b.rnd (h.lo + pl)))
      / b.rnd (2 * b.root h.hi * (b.twoSum a (b.root h.hi)).hi + 1 / 2 ^ 1000))⟩ := rfl
  rw [ew]
  dsimp only
  rw [← e] at w₁ small second ⊢
  have W₂ := o.small
  rw [abs_of_pos (a := (b.twoSum a (b.root h.hi)).hi) (by linarith)] at W₂
  unfold DD.val at v
  set y := b.root h.hi
  set W := (b.twoSum a y).hi
  set l := (b.twoSum a y).lo
  set L := h.lo + pl
  have y₁ : (0 : ℝ) < y := lt_of_lt_of_le (by positivity) y₀
  have W₀ : 0 < W := by linarith
  have S₀ := sqrt_pos.2 hN
  have SS := mul_self_sqrt hN.le
  set S := √N
  set B := |h.hi - y * y| + |L| with hB
  have B₀ : 0 ≤ B := by positivity
  have yW : 0 < y * W := by positivity
  have yW' : 1 / 2 ^ 30 ≤ y * W := by nlinarith
  have Q₀ : 0 ≤ Q := nonneg_of_mul_nonneg_left (B₀.trans small) yW
  -- what y leaves
  set ρ := N - y * y with hρ
  have ρB : |ρ| ≤ B + 2 * η := by
    have t := abs_sub (h.hi - y * y + L) (h.hi + L - N)
    rw [show h.hi - y * y + L - (h.hi + L - N) = ρ by rw [hρ]; ring] at t
    have := abs_add_le (h.hi - y * y) L
    linarith
  have r₁ := b.rnd_err (h.hi - y * y)
  have r₂ := b.rnd_err L
  set q₁ := b.rnd (h.hi - y * y)
  set q₂ := b.rnd L
  have r₃ := b.rnd_err (q₁ + q₂)
  set r := b.rnd (q₁ + q₂)
  have r₄ := abs_sub_abs_le_abs_sub q₁ (h.hi - y * y)
  have r₅ := abs_sub_abs_le_abs_sub q₂ L
  have r₆ := abs_add_le q₁ q₂
  have rρ : |r - ρ| ≤ 2.01 * (U * B) + 7 * η := by
    have t := abs_add_le (r - (q₁ + q₂)) ((q₁ - (h.hi - y * y)) + (q₂ - L) + (h.hi + L - N))
    rw [show r - (q₁ + q₂) + ((q₁ - (h.hi - y * y)) + (q₂ - L) + (h.hi + L - N)) = r - ρ by rw [hρ]; ring] at t
    have t₂ := abs_add_le ((q₁ - (h.hi - y * y)) + (q₂ - L)) (h.hi + L - N)
    have t₃ := abs_add_le (q₁ - (h.hi - y * y)) (q₂ - L)
    have p₀ : 0 ≤ U * |h.hi - y * y| := by positivity
    have p₁ : 0 ≤ U * |L| := by positivity
    have k : U * |q₁ + q₂| ≤ U * (B + (U * B + 2 * η)) := by
      gcongr
      have : U * B = U * |h.hi - y * y| + U * |L| := by rw [hB]; ring
      linarith
    have k₂ : U * (U * B + 2 * η) ≤ 1e-9 * (U * B) + η := by
      have : U * (U * B) ≤ 1e-9 * (U * B) := by gcongr; rw [hU]; norm_num
      have : U * η ≤ 0.1 * η := by gcongr; rw [hU]; norm_num
      linarith
    have : U * B = U * |h.hi - y * y| + U * |L| := by rw [hB]; ring
    linarith
  -- the numerator
  have hl : |l * (2 * y)| ≤ 2 * U * (y * W) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * y)]
    calc _ ≤ U * W * (2 * y) := by gcongr
      _ = _ := by ring
  have ηy : η ≤ 1e-45 * (y * W) := by norm_num at yW' ⊢; linarith
  have n₁ := b.rnd_err (l * (2 * y) + r)
  set n := b.rnd (l * (2 * y) + r)
  set n₀ := l * (2 * y) + ρ with hn₀
  have UB : U * B ≤ U * (Q * (y * W)) := by gcongr
  have n₂ : |n₀| ≤ (Q + 2 * U + 1e-44) * (y * W) := by
    have := abs_add_le (l * (2 * y)) ρ
    linarith
  have n₃ : |n - n₀| ≤ (3.02 * U * Q + 2.01 * U ^ 2 + 1e-43) * (y * W) := by
    have t := abs_add_le (n - (l * (2 * y) + r)) (r - ρ)
    rw [show n - (l * (2 * y) + r) + (r - ρ) = n - n₀ by rw [hn₀]; ring] at t
    have t₂ := abs_sub_abs_le_abs_sub (l * (2 * y) + r) n₀
    rw [show l * (2 * y) + r - n₀ = r - ρ by rw [hn₀]; ring] at t₂
    have t₃ : U * |l * (2 * y) + r| ≤ U * ((Q + 2 * U + 1e-44) * (y * W) + (2.01 * (U * B) + 7 * η)) := by gcongr; linarith
    have t₄ : U * (2.01 * (U * B) + 7 * η) ≤ 1e-9 * (U * B) + η := by
      have : U * (2.01 * (U * B)) ≤ 1e-9 * (U * B) := by
        rw [show U * (2.01 * (U * B)) = U * 2.01 * (U * B) by ring]; gcongr; rw [hU]; norm_num
      have : U * (7 * η) ≤ 0.1 * η := by rw [show U * (7 * η) = U * 7 * η by ring]; gcongr; rw [hU]; norm_num
      linarith
    have t₅ : U * (1e-44 * (y * W)) ≤ 1e-50 * (y * W) := by
      rw [show U * (1e-44 * (y * W)) = U * 1e-44 * (y * W) by ring]; gcongr; rw [hU]; norm_num
    have x₁ : 0 ≤ U * (Q * (y * W)) := by positivity
    nlinarith
  -- the quotient
  have d₀ : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 * y * W := by
    calc (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 30 := by norm_num
      _ ≤ _ := by linarith
  have τs : (1 : ℝ) / 2 ^ 1000 ≤ U * (2 * y * W) / 1000 := by
    have h₁ : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine h₁.trans ?_
    rw [hU]; norm_num at yW' ⊢; linarith
  have quot := ahyp_quot_err b (n := n) (n₀ := n₀) (e := 1.51 * U * Q + 1.005 * U ^ 2 + 1e-43) (q := Q / 2 + U + 1e-44) d₀ (by positivity) τs
    (n₃.trans (by linarith)) (n₂.trans (by linarith))
  set δ := b.rnd (n / b.rnd (2 * y * W + 1 / 2 ^ 1000))
  -- against the logarithm
  set D := (S - y + l) / W with hD
  have Sy : S - y = ρ / (S + y) := by rw [eq_div_iff (by positivity)]; rw [hρ, ← SS]; ring
  have T : S + a = W * (1 + D) := by rw [hD]; field_simp; linarith
  have dD : n₀ / (2 * y * W) - D = ρ ^ 2 / (2 * y * (S + y) ^ 2 * W) := by
    have e₁ : n₀ / (2 * y * W) - D = (ρ - 2 * y * (S - y)) / (2 * y * W) := by rw [hD, hn₀]; field_simp; ring
    have e₂ : ρ - 2 * y * (S - y) = (S - y) ^ 2 := by rw [hρ, ← SS]; ring
    rw [e₁, e₂, Sy]; field_simp
  have dD' : |n₀ / (2 * y * W) - D| ≤ E := by
    rw [dD, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
      _ ≤ (B + 2 * η) ^ 2 := by gcongr
      _ ≤ E * (2 * y * y ^ 2 * W) := second
      _ ≤ E * (2 * y * (S + y) ^ 2 * W) := by gcongr; linarith
  have q₀ : |n₀ / (2 * y * W)| ≤ Q / 2 + U + 1e-44 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * y * W), div_le_iff₀ (by positivity)]
    exact n₂.trans (by linarith)
  have Us : U ≤ 1.2e-16 := by rw [hU]; norm_num
  have UQ : U * Q ≤ 1.2e-16 * Q := by gcongr
  have UU : U ^ 2 ≤ 1.2e-16 * U := by rw [sq]; gcongr
  have D₁ : |D| ≤ Q + 1.1 * U := by
    -- directly: |S − y| ≤ |ρ|/y
    have s₁ : |S - y| ≤ (Q + 1e-44) * W := by
      rw [Sy, abs_div, abs_of_pos (by positivity : 0 < S + y), div_le_iff₀ (by positivity)]
      calc |ρ| ≤ (Q + 1e-44) * (y * W) := by linarith
        _ = (Q + 1e-44) * W * y := by ring
        _ ≤ _ := by gcongr; linarith
    have s₂ := abs_add_le (S - y) l
    rw [hD, abs_div, abs_of_pos W₀, div_le_iff₀ W₀]
    have : (1e-44 : ℝ) ≤ 0.1 * U := by rw [hU]; norm_num
    have : 1e-44 * W ≤ 0.1 * U * W := by gcongr
    linarith
  have lg := log_mul_one_add W₀ (D := D) (D₁.trans (by linarith))
  rw [← T] at lg
  have D₂ : D ^ 2 ≤ (Q + 1.1 * U) ^ 2 := by rw [← sq_abs]; gcongr
  refine ⟨rfl, ?_, ?_⟩
  · have t := abs_sub_abs_le_abs_sub δ (n₀ / (2 * y * W))
    norm_num at *; linarith
  · have t := abs_add_le (δ - n₀ / (2 * y * W)) ((n₀ / (2 * y * W) - D) - (log (S + a) - (log W + D)))
    rw [show δ - n₀ / (2 * y * W) + ((n₀ / (2 * y * W) - D) - (log (S + a) - (log W + D))) = log W + δ - log (S + a) by ring] at t
    have t₂ := abs_sub (n₀ / (2 * y * W) - D) (log (S + a) - (log W + D))
    norm_num at *; nlinarith

/-- The square of a rounded root. -/
theorem root_sq (b : Build) {H : ℝ} (h : 1 / 2 ^ 60 ≤ H) :
    |H - b.root H * b.root H| ≤ 2.01 * U * H ∧ 0 < b.root H := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  have H₀ : 0 < H := lt_of_lt_of_le (by positivity) h
  have r := root_err b H
  have S₀ := sqrt_pos.2 H₀
  have SS := mul_self_sqrt H₀.le
  have S₁ : 1 / 2 ^ 30 ≤ √H := le_sqrt_of_sq_le (le_trans (by norm_num) h)
  set s := √H
  set y := b.root H
  have r' : |y - s| ≤ 1.001 * U * s := by
    have : η ≤ 0.001 * U * s := by
      calc η ≤ 0.001 * U * (1 / 2 ^ 30) := by rw [hU]; norm_num at ηs ⊢; linarith
        _ ≤ _ := by gcongr
    linarith
  have t := abs_le.1 r'
  have u : 1.001 * U * s ≤ 1e-9 * s := by gcongr; rw [hU]; norm_num
  refine ⟨?_, by linarith⟩
  rw [← SS, show s * s - y * y = -((y - s) * (y + s)) by ring, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < y + s)]
  calc _ ≤ 1.001 * U * s * (2.0001 * s) := mul_le_mul r' (by linarith) (by linarith) (by positivity)
    _ ≤ 2.01 * U * (s * s) := by have : 0 ≤ U * (s * s) := by positivity
                                 linarith

theorem arg_top {a y W : ℝ} (a₁ : a ≤ 2 ^ 500) (y₁ : y ≤ 1.01 * (a + 1) + 1) (h : W - (a + y) ≤ U * (a + y) + η) :
    W ≤ 2 ^ 510 := by
  have ηs : η ≤ 1 := by have := η_le_200; norm_num at this ⊢; linarith
  have c : (2 : ℝ) ^ 510 = 1024 * 2 ^ 500 := by rw [show 510 = 10 + 500 by norm_num, pow_add]; norm_num
  have c' : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  rw [c]
  rw [U_val] at h
  set M := (2 : ℝ) ^ 500
  clear_value M
  clear c
  linarith

/-- What acosh's parts leave, against y·W: `l` is the square's low part, `B` what the root leaves with it. -/
theorem acosh_sizes {x y W B l e : ℝ} (e₀ : 2 * U ≤ x - 1) (y₀ : 0 < y) (W₁ : x ≤ W) (B₀ : 0 ≤ B) (he : 0 ≤ e)
    (e₁ : e ≤ 1e-20 * (U * (y * y))) (T : B + 2 * η ≤ 3.0101 * U * (y * y) + l) (yx : y ≤ 1.001 * x) (l₁ : l ≤ U * (x * x) + e)
    (one : x ≤ 2 → 1.9999 * (x - 1) ≤ y * y ∧ y * y ≤ 2.00001 * ((x - 1) + (x - 1) ^ 2) ∧ l ≤ (x - 1) ^ 2 + e)
    (two : 2 ≤ x → x * x ≤ 2 * (y * y)) :
    B + 2 * η ≤ 8.1e-13 * (y * W) ∧ (B + 2 * η) ^ 2 ≤ 2.3e-21 * (2 * y * y ^ 2 * W) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have W₀ : 1 ≤ W := by linarith
  have B₁ : 0 ≤ B + 2 * η := by linarith
  have yy : 0 < y * y := by positivity
  have UU : 0 ≤ U * (y * y) := by positivity
  by_cases small : x - 1 ≤ 1e-8
  · obtain ⟨d₁, d₂, d₃⟩ := one (by linarith)
    set ε := x - 1
    have εp : 0 < ε := by linarith
    have s : ε ^ 2 ≤ 1e-8 * ε := by rw [sq]; gcongr
    have e₂ : y * y ≤ 2.0001e-8 := by linarith
    have e₃ : y ≤ 1.4143e-4 := by
      by_contra hc
      push Not at hc
      have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1.4143e-4) hc.le
      linarith
    have c : B + 2 * η ≤ 5.01e-9 * (y * y) := by
      have u : U * (y * y) ≤ 1.2e-16 * (y * y) := by gcongr; rw [hU]; norm_num
      linarith
    constructor
    · calc _ ≤ 5.01e-9 * (y * y) := c
        _ ≤ 5.01e-9 * (y * 1.4143e-4) := by gcongr
        _ ≤ 8.1e-13 * (y * 1) := by linarith
        _ ≤ _ := by gcongr
    · calc _ ≤ (5.01e-9 * (y * y)) ^ 2 := by gcongr
        _ = 5.01e-9 ^ 2 * (y * y ^ 2) * y := by ring
        _ ≤ 5.01e-9 ^ 2 * (y * y ^ 2) * 1.4143e-4 := by gcongr
        _ ≤ 4.6e-21 * (y * y ^ 2) * 1 := by
            have : 0 ≤ y * y ^ 2 := by positivity
            norm_num; linarith
        _ ≤ 4.6e-21 * (y * y ^ 2) * W := by gcongr
        _ = _ := by ring
  · push Not at small
    have x₀ : 0 < x := by linarith
    have k : x ≤ 7078.2 * y := by
      have : x * x ≤ 5.01e7 * (y * y) := by
        rcases le_total x 2 with h2 | h2
        · have d₁ := (one h2).1
          have : x * x ≤ 1 + 3 * (x - 1) := by nlinarith
          linarith
        · have := two h2; linarith
      by_contra hc
      push Not at hc
      have := mul_self_le_mul_self (by positivity : 0 ≤ 7078.2 * y) hc.le
      linarith
    have c : B + 2 * η ≤ U * (x * (x + 3.1 * y)) := by
      have t₁ : y * y ≤ 1.001 * x * y := mul_le_mul_of_nonneg_right yx y₀.le
      have t₂ : U * (y * y) ≤ U * (1.001 * x * y) := mul_le_mul_of_nonneg_left t₁ U₀.le
      have t₃ : 0 ≤ U * (x * y) := by positivity
      linarith
    constructor
    · calc _ ≤ U * (x * (x + 3.1 * y)) := c
        _ ≤ U * (x * (7078.2 * y + 3.1 * y)) := by gcongr
        _ = (U * 7081.3) * (y * x) := by ring
        _ ≤ 8.1e-13 * (y * W) := by gcongr; rw [hU]; norm_num
    · calc _ ≤ (U * (x * (x + 3.1 * y))) ^ 2 := by gcongr
        _ = U ^ 2 * (x * (x + 3.1 * y) ^ 2) * x := by ring
        _ ≤ U ^ 2 * (7078.2 * y * (7078.2 * y + 3.1 * y) ^ 2) * W := by gcongr
        _ = (U ^ 2 * (7078.2 * 7081.3 ^ 2)) * (y * y ^ 2 * W) := by ring
        _ ≤ 4.6e-21 * (y * y ^ 2 * W) := by gcongr; rw [hU]; norm_num
        _ = _ := by ring

/-- **asinh's argument.** -/
theorem quickAsinhArg_err (b : Build) {a : ℝ} (ha : IsDouble a) (a₀ : 0 ≤ a) (a₁ : a ≤ 2 ^ 500) :
    let w := b.quickAsinhArg a
    IsDouble w.hi ∧ 1 ≤ w.hi ∧ w.hi ≤ 2 ^ 510 ∧ |w.lo| ≤ 1e-12 ∧ |log w.hi + w.lo - arsinh a| ≤ 2.31e-21 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec ha ha
  obtain ⟨h₁, h₂, h₃⟩ := b.twoSum_spec p₁ isDouble_one
  have aa : 0 ≤ a * a := mul_nonneg a₀ a₀
  rw [abs_of_nonneg aa] at p₄ p₅
  set p := b.twoProd a a with hp
  set h := b.twoSum p.hi 1 with hh
  have p₀ : 0 ≤ p.hi := b.rnd_nonneg aa
  have H₁ : 1 ≤ h.hi := by
    rw [h₃]; have := b.rnd_mono (by linarith : (1 : ℝ) ≤ p.hi + 1); rwa [b.rnd_eq isDouble_one] at this
  have hl := h₁.small
  rw [abs_of_pos (a := h.hi) (by linarith)] at hl
  unfold DD.val at h₂ p₃
  obtain ⟨y₁, y₂⟩ := root_sq b (H := h.hi) (le_trans (by norm_num) H₁)
  have y₃ : 1 ≤ b.root h.hi := by
    rw [b.root_eq]; have := b.rnd_mono (one_le_sqrt.2 H₁); rwa [b.rnd_eq isDouble_one] at this
  have yd : IsDouble (b.root h.hi) := by rw [b.root_eq]; exact b.rnd_double _
  have W₁ : b.root h.hi ≤ b.rnd (a + b.root h.hi) := by
    have := b.rnd_mono (by linarith : b.root h.hi ≤ a + b.root h.hi); rwa [b.rnd_eq yd] at this
  have Wup := b.rnd_err (a + b.root h.hi)
  set y := b.root h.hi with hy
  set W := b.rnd (a + y) with hW
  have q₁ := abs_le.1 p₄; have q₂ := abs_le.1 hl; have q₃ := abs_le.1 y₁
  have ah : a * a ≤ 1.0001 * h.hi := by rw [hU] at *; linarith
  have Hy : h.hi ≤ 1.0001 * (y * y) := by rw [hU] at *; linarith
  have T : |h.hi - y * y| + |h.lo + p.lo| + 2 * η ≤ 4.03 * U * (y * y) := by
    have t := abs_add_le h.lo p.lo
    have : 0 ≤ U * (y * y) := by positivity
    have k₁ : U * h.hi ≤ U * (1.0001 * (y * y)) := by gcongr
    have k₂ : U * (a * a) ≤ U * (1.0001 * (1.0001 * (y * y))) := mul_le_mul_of_nonneg_left (by linarith) U₀.le
    have k₃ : 4 * η ≤ 0.0001 * U * (y * y) := by
      have : (1 : ℝ) ≤ y * y := by nlinarith
      calc 4 * η ≤ 0.0001 * U * 1 := by rw [hU]; linarith
        _ ≤ _ := by gcongr
    linarith
  have yW : y * y ≤ y * W := by gcongr
  have N₀ : 0 < 1 + a ^ 2 := by positivity
  have T₀ : 0 ≤ |h.hi - y * y| + |h.lo + p.lo| := by positivity
  obtain ⟨w₁, w₂, w₃⟩ := quickRootArg_err b (a := a) (N := 1 + a ^ 2) (pl := p.lo) (Q := 4.03 * U) (E := 8.2 * U ^ 2) (h := h) ha N₀
    (by rw [show h.hi + (h.lo + p.lo) - (1 + a ^ 2) = p.hi + p.lo - a * a by linarith]; linarith)
    (le_trans (by norm_num) y₃) (by rw [← hy, ← hW]; linarith)
    (by rw [← hy, ← hW]
        have : 4.03 * U * (y * y) ≤ 4.03 * U * (y * W) := by gcongr
        linarith) (by rw [hU]; norm_num) (by positivity)
    (by rw [← hy, ← hW]
        calc _ ≤ (4.03 * U * (y * y)) ^ 2 := by gcongr
          _ = 16.2409 * U ^ 2 * (y ^ 2 * (y * y)) := by ring
          _ ≤ 16.4 * U ^ 2 * (y ^ 2 * (y * W)) := by gcongr; norm_num
          _ = _ := by ring)
  intro w
  change w.hi = W at w₁
  change |w.lo| ≤ _ at w₂
  change |log w.hi + w.lo - _| ≤ _ at w₃
  refine ⟨by rw [w₁]; exact b.rnd_double _, by linarith, ?_, w₂.trans (by rw [hU]; norm_num), ?_⟩
  · rw [w₁]
    have y₄ : y ≤ 1.01 * (a + 1) + 1 := by
      have : h.hi ≤ 1.001 * (a * a + 1) := by rw [hU] at *; linarith
      by_contra hc
      push Not at hc
      have := mul_self_le_mul_self (by linarith : 0 ≤ 1.01 * (a + 1) + 1) hc.le
      rw [hU] at y₁ q₃; nlinarith
    have t := (abs_le.1 Wup).2
    rw [abs_of_nonneg (by linarith)] at t
    exact arg_top a₁ y₄ t
  · rw [show arsinh a = log (√(1 + a ^ 2) + a) by unfold arsinh; rw [add_comm]]
    refine w₃.trans ?_
    rw [hU]; norm_num

set_option maxHeartbeats 1000000 in
/-- **acosh's argument.** Next to 1 the square's low part is at most (x − 1)², elsewhere half a last bit; both against the root
of 2(x − 1). -/
theorem quickAcoshArg_err (b : Build) {x : ℝ} (hx : IsDouble x) (x₀ : 1 ≤ x) (x₁ : x ≤ 2 ^ 500) :
    let w := b.quickAcoshArg x
    IsDouble w.hi ∧ 1 ≤ w.hi ∧ w.hi ≤ 2 ^ 510 ∧ |w.lo| ≤ 1e-12 ∧ |log w.hi + w.lo - arcosh x| ≤ 2.31e-21 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  rcases x₀.eq_or_lt with rfl | x₀
  · have z := b.rnd_zero
    have o := b.rnd_eq isDouble_one
    have n := b.rnd_eq isDouble_one.neg
    have ez : b.quickAcoshArg 1 = ⟨1, 0⟩ := by
      simp [Machine.quickAcoshArg, Machine.quickRootArg, Machine.twoProd, Machine.fastTwoSum, Machine.twoSum, b.root_eq, z, o, n]
    intro w
    rw [show w = ⟨1, 0⟩ from ez]
    refine ⟨isDouble_one, le_rfl, one_le_pow₀ (by norm_num), by norm_num, ?_⟩
    rw [show arcosh 1 = 0 by simp]; norm_num
  have past := hx.past_one x₀
  set ε := x - 1 with hε
  have ε₀ : 2 * U ≤ ε := by linarith
  have xe : x = 1 + ε := by rw [hε]; ring
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hx hx
  have xx : 1 ≤ x * x := by nlinarith
  rw [abs_of_nonneg (a := x * x) (by linarith)] at p₄ p₅
  have P₁ : 1 ≤ (b.twoProd x x).hi := by
    have := b.rnd_mono xx; rwa [b.rnd_eq isDouble_one] at this
  obtain ⟨h₁, h₂, h₃⟩ := b.fastTwoSum_spec p₁ isDouble_one.neg (.inl (by rw [abs_neg, abs_one, abs_of_pos (lt_of_lt_of_le one_pos P₁)]; exact P₁))
  have near : ∀ d, IsDouble d → |(b.twoProd x x).hi - x * x| ≤ |d - x * x| := b.rnd_nearest (x * x)
  have mono : ∀ d, IsDouble d → d ≤ x * x → d ≤ (b.twoProd x x).hi := fun d hd h => by
    have := b.rnd_mono h; rwa [b.rnd_eq hd] at this
  set p := b.twoProd x x with hp
  set h := b.fastTwoSum p.hi (-1) with hh
  unfold DD.val at h₂ p₃
  have hl := h₁.small
  have Hn : 0 ≤ h.hi := by rw [h₃]; exact b.rnd_nonneg (by linarith)
  rw [abs_of_nonneg Hn] at hl
  have q₁ := abs_le.1 p₄; have q₂ := abs_le.1 hl
  -- next to 1
  have dbl : x ≤ 2 → 2 * ε ≤ p.hi - 1 ∧ p.hi - 1 ≤ 2 * ε + 2 * ε ^ 2 ∧ |p.lo| ≤ ε ^ 2 + η := fun h2 => by
    have d : IsDouble (2 * x - 1) := by
      obtain ⟨n, hn⟩ := hx.multiple_of (t := -52) (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
      have z : (2 : ℝ) ^ (-52 : ℤ) = 1 / 4503599627370496 := by norm_num
      rw [z] at hn
      have n₁ : (n : ℝ) ≤ 9007199254740992 := by linarith
      have n₀ : (4503599627370496 : ℝ) ≤ n := by linarith
      have n₁' : n ≤ 9007199254740992 := by exact_mod_cast n₁
      have n₀' : 4503599627370496 ≤ n := by exact_mod_cast n₀
      refine ⟨n - 2251799813685248, -51, by rw [abs_lt]; omega, by norm_num, ?_⟩
      have z : (2 : ℝ) ^ (-51 : ℤ) = 1 / 2251799813685248 := by norm_num
      rw [z, hn]; push_cast; ring
    have e : x * x - (2 * x - 1) = ε ^ 2 := by rw [hε]; ring
    have n := near _ d
    rw [show 2 * x - 1 - x * x = -(ε ^ 2) by rw [← e]; ring, abs_neg, abs_of_nonneg (sq_nonneg ε)] at n
    have m := mono _ d (by linarith [sq_nonneg ε])
    have n' := abs_le.1 n
    refine ⟨by linarith, by linarith, ?_⟩
    have t := abs_sub (p.hi + p.lo - x * x) (p.hi - x * x)
    rw [show p.hi + p.lo - x * x - (p.hi - x * x) = p.lo by ring] at t
    linarith
  have Hlow : 1 / 2 ^ 60 ≤ h.hi := by
    rcases le_total x 2 with h2 | h2
    · have := (dbl h2).1; rw [hU] at *; norm_num; linarith
    · rw [hU] at *; norm_num; nlinarith
  obtain ⟨y₁, y₂⟩ := root_sq b Hlow
  have y₀ : 1 / 2 ^ 30 ≤ b.root h.hi := by
    rw [b.root_eq]
    have := b.rnd_mono (le_sqrt_of_sq_le (le_trans (by norm_num) Hlow) : (1 : ℝ) / 2 ^ 30 ≤ √h.hi)
    rwa [b.rnd_eq ⟨1, -30, by norm_num, by norm_num, by norm_num⟩] at this
  have W₁ : x ≤ b.rnd (x + b.root h.hi) := by
    have := b.rnd_mono (by linarith : x ≤ x + b.root h.hi); rwa [b.rnd_eq hx] at this
  have Wup := b.rnd_err (x + b.root h.hi)
  set y := b.root h.hi with hy
  set W := b.rnd (x + y) with hW
  have q₃ := abs_le.1 y₁
  have yy : 1 / 2 ^ 60 ≤ y * y := by nlinarith
  have Hy : h.hi ≤ 1.0000001 * (y * y) := by rw [hU] at *; linarith
  have yH : y * y ≤ 1.0000001 * h.hi := by rw [hU] at *; linarith
  have yx : y ≤ 1.001 * x := by
    by_contra hc
    push Not at hc
    have := mul_self_le_mul_self (by linarith : 0 ≤ 1.001 * x) hc.le
    rw [hU] at *; nlinarith
  have η' : 10 * η ≤ 1e-20 * (U * (y * y)) := by
    calc 10 * η ≤ 1e-20 * (U * (1 / 2 ^ 60)) := by rw [hU]; norm_num at ηs ⊢; linarith
      _ ≤ _ := by gcongr
  have T : |h.hi - y * y| + |h.lo + p.lo| + 2 * η ≤ 3.0101 * U * (y * y) + |p.lo| := by
    have t := abs_add_le h.lo p.lo
    have : 0 ≤ U * (y * y) := by positivity
    have k₁ : U * h.hi ≤ U * (1.0000001 * (y * y)) := by gcongr
    linarith
  have T₀ : 0 ≤ |h.hi - y * y| + |h.lo + p.lo| := by positivity
  set B := |h.hi - y * y| + |h.lo + p.lo|
  have W₀ : 1 ≤ W := by linarith
  have one : x ≤ 2 → 1.9999 * ε ≤ y * y ∧ y * y ≤ 2.00001 * (ε + ε ^ 2) ∧ |p.lo| ≤ ε ^ 2 + 2 * η := fun h2 => by
    obtain ⟨d₁, d₂, d₃⟩ := dbl h2
    clear dbl T yx W₁ Wup near mono y₁
    have : 0 ≤ ε ^ 2 := sq_nonneg _
    rw [hU] at q₂
    exact ⟨by linarith, by linarith, by linarith⟩
  have two : 2 ≤ x → x * x ≤ 2 * (y * y) := fun h2 => by
    have : 4 ≤ x * x := by nlinarith
    clear dbl T yx W₁ Wup near mono y₁ one
    rw [hU] at q₁ q₂
    linarith
  have main := acosh_sizes (e := 2 * η) ε₀ y₂ W₁ T₀ (by linarith) (by linarith) T yx p₅ one two
  have N₀ : 0 < x ^ 2 - 1 := by nlinarith
  obtain ⟨w₁, w₂, w₃⟩ := quickRootArg_err b (a := x) (N := x ^ 2 - 1) (pl := p.lo) (Q := 8.1e-13) (E := 2.3e-21) (h := h) hx N₀
    (by rw [show h.hi + (h.lo + p.lo) - (x ^ 2 - 1) = p.hi + p.lo - x * x by linarith]; linarith)
    y₀ W₀ (by linarith [main.1]) (by norm_num) (by norm_num) main.2
  intro w
  change w.hi = W at w₁
  change |w.lo| ≤ _ at w₂
  change |log w.hi + w.lo - _| ≤ _ at w₃
  refine ⟨by rw [w₁]; exact b.rnd_double _, by linarith, ?_, w₂.trans (by rw [hU]; norm_num), ?_⟩
  · rw [w₁]
    have t := (abs_le.1 Wup).2
    rw [abs_of_nonneg (by linarith)] at t
    exact arg_top x₁ (by linarith) t
  · rw [show arcosh x = log (√(x ^ 2 - 1) + x) by unfold arcosh; rw [add_comm]]
    refine w₃.trans ?_
    rw [hU]; norm_num

set_option maxHeartbeats 1000000 in
/-- **atanh's argument**, (1 + x)/(1 − x). -/
theorem quickAtanhArg_err (b : Build) {x : ℝ} (hx : IsDouble x) (h : |x| < 1) :
    let w := b.quickAtanhArg x
    IsDouble w.hi ∧ 1 / 2 ^ 60 ≤ w.hi ∧ w.hi ≤ 2 ^ 60 ∧ |w.lo| ≤ 1e-12 ∧ |log w.hi + w.lo - 2 * artanh x| ≤ 1e-30 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηt : η ≤ 1 / 2 ^ 200 * (1 / 2 ^ 200) := by
    rw [show (1 : ℝ) / 2 ^ 200 * (1 / 2 ^ 200) = 2 ^ (-400 : ℤ) by
      rw [show (-400 : ℤ) = -200 + -200 by norm_num, zpow_add₀ (by norm_num), zpow_neg, one_div]; rfl]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ηs : η ≤ 1e-100 := ηt.trans (by norm_num)
  have far := hx.abs.below_one h
  obtain ⟨x₁, x₂⟩ := abs_le.1 far
  have one := isDouble_one
  have side : ∀ z, IsDouble z → |z| ≤ 1 - U → (b.fastTwoSum 1 z).hi + (b.fastTwoSum 1 z).lo = 1 + z ∧
      |(b.fastTwoSum 1 z).lo| ≤ U * (b.fastTwoSum 1 z).hi ∧ U / 1.01 ≤ (b.fastTwoSum 1 z).hi ∧ (b.fastTwoSum 1 z).hi ≤ 2.01 := by
    intro z hz zb
    obtain ⟨o, v, e⟩ := b.fastTwoSum_spec one hz (.inl (by rw [abs_one]; linarith))
    obtain ⟨z₁, z₂⟩ := abs_le.1 zb
    have p : 0 ≤ (b.fastTwoSum 1 z).hi := by rw [e]; exact b.rnd_nonneg (by linarith)
    have s := o.small
    rw [abs_of_nonneg p] at s
    unfold DD.val at v
    have t := abs_le.1 s
    refine ⟨v, s, ?_, ?_⟩ <;> rw [hU] at * <;> linarith
  obtain ⟨n₁, n₂, n₃, n₄⟩ := side x hx far
  obtain ⟨d₁, d₂, d₃, d₄⟩ := side (-x) hx.neg (by rwa [abs_neg])
  clear side
  intro w
  have ew : w = ⟨b.rnd ((b.fastTwoSum 1 x).hi / (b.fastTwoSum 1 (-x)).hi),
      b.rnd (b.rnd (b.rnd ((b.fastTwoSum 1 x).hi - b.rnd ((b.fastTwoSum 1 x).hi / (b.fastTwoSum 1 (-x)).hi) * (b.fastTwoSum 1 (-x)).hi)
        + b.rnd ((b.fastTwoSum 1 x).lo - b.rnd ((b.fastTwoSum 1 x).hi / (b.fastTwoSum 1 (-x)).hi) * (b.fastTwoSum 1 (-x)).lo))
        / (b.fastTwoSum 1 x).hi)⟩ := rfl
  rw [ew]
  dsimp only
  clear ew w
  generalize (b.fastTwoSum 1 x).hi = nh at *
  generalize (b.fastTwoSum 1 x).lo = nl at *
  generalize (b.fastTwoSum 1 (-x)).hi = dh at *
  generalize (b.fastTwoSum 1 (-x)).lo = dl at *
  have small : (0 : ℝ) < U / 1.01 := by positivity
  have np : 0 < nh := by linarith
  have dp : 0 < dh := by linarith
  have Q₀ : 0 < nh / dh := by positivity
  have lo : 1 / 2 ^ 56 ≤ nh / dh := by rw [le_div_iff₀ dp]; rw [hU] at n₃; norm_num at n₃ ⊢; linarith
  have hi : nh / dh ≤ 2 ^ 56 := by rw [div_le_iff₀ dp]; rw [hU] at d₃; norm_num at d₃ ⊢; linarith
  have r := b.rnd_err_normal (x := nh / dh) (by
    rw [abs_of_pos Q₀]
    refine le_trans ?_ lo
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-56 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num)
  rw [abs_of_pos Q₀] at r
  have rd := b.rnd_double (nh / dh)
  set q := b.rnd (nh / dh)
  have r' := abs_le.1 r
  have uq : U * (nh / dh) ≤ 1e-9 * (nh / dh) := by gcongr; rw [hU]; norm_num
  have q₀ : 0 < q := by linarith
  -- what the quotient leaves
  have e₁ : |nh - q * dh| ≤ U * nh := by
    rw [show nh - q * dh = -((q - nh / dh) * dh) by field_simp; ring, abs_neg, abs_mul, abs_of_pos dp]
    calc _ ≤ U * (nh / dh) * dh := by gcongr
      _ = _ := by field_simp
  have e₂ := abs_le.1 e₁
  have un : U * nh ≤ 1.2e-16 * nh := by gcongr; rw [hU]; norm_num
  have e₃ : |q * dl| ≤ 1.00001 * U * nh := by
    rw [abs_mul, abs_of_pos q₀]
    calc _ ≤ q * (U * dh) := by gcongr
      _ = U * (q * dh) := by ring
      _ ≤ U * (1.00001 * nh) := mul_le_mul_of_nonneg_left (by linarith) U₀.le
      _ = _ := by ring
  have e₄ := abs_sub nl (q * dl)
  set ρ := (nh - q * dh) + (nl - q * dl) with hρ
  have ρ₁ : |ρ| ≤ 3.0001 * U * nh := by have := abs_add_le (nh - q * dh) (nl - q * dl); linarith
  have g₁ := b.rnd_err (nh - q * dh)
  have g₂ := b.rnd_err (nl - q * dl)
  set G₁ := b.rnd (nh - q * dh)
  set G₂ := b.rnd (nl - q * dl)
  have g₃ := b.rnd_err (G₁ + G₂)
  set G := b.rnd (G₁ + G₂)
  have UU : U * (U * nh) ≤ 1.2e-16 * (U * nh) := by gcongr; rw [hU]; norm_num
  have ηn : η ≤ 1e-60 * (U ^ 2 * nh) := by
    calc η ≤ 1e-60 * (U ^ 2 * (U / 1.01)) := ηt.trans (by rw [hU]; norm_num)
      _ ≤ _ := by gcongr
  have s₁ : U * |nh - q * dh| ≤ U * (U * nh) := by gcongr
  have s₂ : U * |nl - q * dl| ≤ U * (2.00001 * U * nh) := by gcongr; linarith
  have gρ : |G₁ + G₂ - ρ| ≤ 3.0001 * (U ^ 2 * nh) := by
    have t := abs_add_le (G₁ - (nh - q * dh)) (G₂ - (nl - q * dl))
    rw [show G₁ - (nh - q * dh) + (G₂ - (nl - q * dl)) = G₁ + G₂ - ρ by rw [hρ]; ring] at t
    have : U * (U * nh) = U ^ 2 * nh := by ring
    linarith
  have GU : U * |G₁ + G₂| ≤ 3.001 * (U ^ 2 * nh) := by
    have t := abs_sub_abs_le_abs_sub (G₁ + G₂) ρ
    have u : U ^ 2 * nh ≤ 1.2e-16 * (U * nh) := by linarith [UU, (by ring : U * (U * nh) = U ^ 2 * nh)]
    have : 0 ≤ U * nh := by positivity
    calc _ ≤ U * (3.0002 * U * nh) := by gcongr; linarith
      _ = 3.0002 * (U ^ 2 * nh) := by ring
      _ ≤ _ := by have : 0 ≤ U ^ 2 * nh := by positivity
                  linarith
  have Gρ : |G - ρ| ≤ 6.002 * U ^ 2 * nh := by
    have t := abs_add_le (G - (G₁ + G₂)) (G₁ + G₂ - ρ)
    rw [sub_add_sub_cancel] at t
    have : 0 ≤ U ^ 2 * nh := by positivity
    linarith
  -- over the numerator
  have k₁ : |G / nh - ρ / nh| ≤ 6.002 * U ^ 2 := by
    rw [← sub_div, abs_div, abs_of_pos np, div_le_iff₀ np]; exact Gρ
  have k₂ : |ρ / nh| ≤ 3.0001 * U := by rw [abs_div, abs_of_pos np, div_le_iff₀ np]; exact ρ₁
  have k₃ := b.rnd_err (G / nh)
  set δ := b.rnd (G / nh)
  have U2 : U ^ 2 ≤ 1.2e-16 * U := by rw [sq]; gcongr; rw [hU]; norm_num
  have k₄ : |δ - ρ / nh| ≤ 9.01 * U ^ 2 + η := by
    have t := abs_add_le (δ - G / nh) (G / nh - ρ / nh)
    rw [sub_add_sub_cancel] at t
    have t₂ := abs_sub_abs_le_abs_sub (G / nh) (ρ / nh)
    have : U * |G / nh| ≤ U * (3.0002 * U) := by gcongr; linarith
    have : U * (3.0002 * U) = 3.0002 * U ^ 2 := by ring
    have : 0 ≤ U ^ 2 := sq_nonneg _
    linarith
  -- against the exact quotient
  set m := nh + nl - ρ with hm
  have mq : m = q * (dh + dl) := by rw [hm, hρ]; ring
  have m₀ : 0.99999 * nh ≤ m := by have := abs_le.1 ρ₁; have := abs_le.1 n₂; linarith
  have mp : 0 < m := by linarith
  have R : (1 + x) / (1 - x) = q * (1 + ρ / m) := by
    have dv : 0 < dh + dl := by by_contra hc; push Not at hc; nlinarith
    rw [show 1 - x = dh + dl by linarith, ← n₁, show nh + nl = m + ρ by rw [hm]; ring, div_eq_iff dv.ne']
    rw [show q * (1 + ρ / m) * (dh + dl) = q * (dh + dl) * (1 + ρ / m) by ring, ← mq]; field_simp
  have D₁ : |ρ / m| ≤ 3.001 * U := by
    rw [abs_div, abs_of_pos mp, div_le_iff₀ mp]
    refine ρ₁.trans ?_
    calc _ ≤ 3.0001 * U * (1.0001 * m) := by gcongr; linarith
      _ ≤ _ := by have : 0 ≤ U * m := by positivity
                  linarith
  have D₂ : |ρ / nh - ρ / m| ≤ 12.1 * U ^ 2 := by
    rw [show ρ / nh - ρ / m = ρ / nh * ((nl - ρ) / m) by rw [hm] at mp ⊢; field_simp; ring]
    have : |(nl - ρ) / m| ≤ 4.001 * U := by
      rw [abs_div, abs_of_pos mp, div_le_iff₀ mp]
      have := abs_sub nl ρ
      calc _ ≤ 4.0001 * U * nh := by linarith
        _ ≤ 4.0001 * U * (1.0001 * m) := by gcongr; linarith
        _ ≤ _ := by have : 0 ≤ U * m := by positivity
                    linarith
    refine (abs_mul_le k₂ this).trans ?_
    have : 0 ≤ U ^ 2 := by positivity
    linarith
  have L := log_mul_one_add q₀ (D := ρ / m) (D₁.trans (by rw [hU]; norm_num))
  have D₃ : (ρ / m) ^ 2 ≤ (3.001 * U) ^ 2 := by rw [← sq_abs]; gcongr
  refine ⟨rd, ?_, ?_, ?_, ?_⟩
  · norm_num at lo ⊢; linarith
  · norm_num at hi ⊢; linarith
  · have := abs_sub_abs_le_abs_sub δ (ρ / nh)
    rw [hU] at *; norm_num at *; linarith
  · rw [artanh_eq_half_log ⟨by linarith, by linarith⟩, show 2 * (1 / 2 * log ((1 + x) / (1 - x))) = log ((1 + x) / (1 - x)) by ring, R]
    have t := abs_add_le (δ - ρ / nh) ((ρ / nh - ρ / m) - (log (q * (1 + ρ / m)) - (log q + ρ / m)))
    rw [show δ - ρ / nh + ((ρ / nh - ρ / m) - (log (q * (1 + ρ / m)) - (log q + ρ / m))) = log q + δ - log (q * (1 + ρ / m)) by ring] at t
    have t₂ := abs_sub (ρ / nh - ρ / m) (log (q * (1 + ρ / m)) - (log q + ρ / m))
    have : 9.01 * U ^ 2 + 1e-100 + 12.1 * U ^ 2 + 1.12 * (3.001 * U) ^ 2 ≤ 1e-30 := by rw [hU]; norm_num
    linarith

/-! ## The parts -/

theorem ahypLog_near (b : Build) {W δ y : ℝ} (hW : IsDouble W) (W₀ : 1 / 2 ^ 60 ≤ W) (W₁ : W ≤ 2 ^ 510) (hδ : |δ| ≤ 1e-12)
    (h : |log W + δ - y| ≤ 2.31e-21) : (b.quickLogOf W δ).Near y 4.9e-21 2.24e-5 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := quickLogOf_near b hW
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) W₀)
    (W₁.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hδ
  set v := b.quickLogOf W δ
  have t := abs_add_le (v.a * v.e) v.r
  have l : |v.a * v.e + v.r| ≤ 2.231e-5 := by linarith
  refine ⟨h₁, h₂, h₃, h₄.trans (by norm_num), l.trans (by norm_num), ?_⟩
  have e := abs_add_le (v.p + (v.a * v.e + v.r) - (log W + δ)) (log W + δ - y)
  rw [sub_add_sub_cancel] at e
  have : U * (|v.r| + |v.a * v.e + v.r|) ≤ U * (1.1e-7 + 2.231e-5) := by have := U_pos; gcongr
  rw [U_val] at *
  linarith

theorem QuickParts.Near.neg {v : QuickParts ℝ} {y E L : ℝ} (h : v.Near y E L) : (v.signed (-1)).Near (-y) E L := by
  have e₁ : -1 * v.a * v.e + -1 * v.r = -(v.a * v.e + v.r) := by ring
  refine ⟨by simpa [QuickParts.signed] using h.p.neg, by simpa [QuickParts.signed] using h.a.neg,
    by simpa [QuickParts.signed] using h.r.neg, h.e, ?_, ?_⟩
  · change |-1 * v.a * v.e + -1 * v.r| ≤ L
    rw [e₁, abs_neg]; exact h.rest
  · change |-1 * v.p + (-1 * v.a * v.e + -1 * v.r) - -y| + U * (|-1 * v.r| + |-1 * v.a * v.e + -1 * v.r|) ≤ E
    rw [e₁, abs_neg, show -1 * v.p + -(v.a * v.e + v.r) - -y = -(v.p + (v.a * v.e + v.r) - y) by ring, abs_neg, neg_one_mul, abs_neg]
    exact h.err

/-- **asinh's kernel**, in every build. -/
theorem quickAsinh_near (b : Build) {x : ℝ} (hx : IsDouble x) (h : |x| ≤ 2 ^ 500) :
    (b.quickAsinhParts x).Near (arsinh x) 5e-21 2.24e-5 := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := quickAsinhArg_err b hx.abs (abs_nonneg x) h
  have n := ahypLog_near b w₁ (le_trans (by norm_num) w₂) w₃ w₄ w₅
  have m : ∀ {v : QuickParts ℝ} {y}, v.Near y 4.9e-21 2.24e-5 → v.Near y 5e-21 2.24e-5 := fun h =>
    ⟨h.p, h.a, h.r, h.e, h.rest, h.err.trans (by norm_num)⟩
  refine m ?_
  change ((b.quickLogOf (b.quickAsinhArg |x|).hi (b.quickAsinhArg |x|).lo).signed (if x < 0 then -1 else 1)).Near _ _ _
  split_ifs with s
  · rw [show arsinh x = -arsinh |x| by rw [abs_of_neg s, arsinh_neg, neg_neg]]
    exact n.neg
  · rw [abs_of_nonneg (not_lt.1 s)] at n ⊢
    simpa [QuickParts.signed] using n

/-- **acosh's kernel**, in every build. -/
theorem quickAcosh_near (b : Build) {x : ℝ} (hx : IsDouble x) (x₀ : 1 ≤ x) (h : x ≤ 2 ^ 500) :
    (b.quickAcoshParts x).Near (arcosh x) 5e-21 2.24e-5 := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := quickAcoshArg_err b hx x₀ h
  have n := ahypLog_near b w₁ (le_trans (by norm_num) w₂) w₃ w₄ w₅
  exact ⟨n.p, n.a, n.r, n.e, n.rest, n.err.trans (by norm_num)⟩

/-- **atanh's kernel**, in every build. -/
theorem quickAtanh_near (b : Build) {x : ℝ} (hx : IsDouble x) (h : |x| < 1) :
    (b.quickAtanhParts x).Near (artanh x) 5e-21 2.24e-5 := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := quickAtanhArg_err b hx h
  have n := ahypLog_near b w₁ w₂ (w₃.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) w₄ (w₅.trans (by norm_num))
  change (⟨b.rnd ((b.quickLogOf (b.quickAtanhArg x).hi (b.quickAtanhArg x).lo).p / 2),
    b.rnd ((b.quickLogOf (b.quickAtanhArg x).hi (b.quickAtanhArg x).lo).a / 2),
    (b.quickLogOf (b.quickAtanhArg x).hi (b.quickAtanhArg x).lo).e,
    b.rnd ((b.quickLogOf (b.quickAtanhArg x).hi (b.quickAtanhArg x).lo).r / 2)⟩ : QuickParts ℝ).Near _ _ _
  have e₀ := (quickLogOf_near b w₁ (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) w₂)
    (w₃.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) w₄).2.2.2.1
  set v := b.quickLogOf (b.quickAtanhArg x).hi (b.quickAtanhArg x).lo
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηs : η ≤ 1e-50 := by have := η_le_200; norm_num at this ⊢; linarith
  have half : ∀ z, IsDouble z → |b.rnd (z / 2) - z / 2| ≤ η := fun z hz => by
    have := b.rnd_mul_zpow hz (-1); rwa [zpow_neg_one, ← div_eq_mul_inv] at this
  have hp := half _ n.p; have ha := half _ n.a; have hr := half _ n.r
  have err := n.err; have rest := n.rest
  set P := b.rnd (v.p / 2); set A := b.rnd (v.a / 2); set R := b.rnd (v.r / 2)
  have hae : |(A - v.a / 2) * v.e| ≤ η * 2 := abs_mul_le ha e₀
  have t₁ : |A * v.e + R - (v.a * v.e + v.r) / 2| ≤ 3 * η := by
    have := abs_add_le ((A - v.a / 2) * v.e) (R - v.r / 2)
    rw [show (A - v.a / 2) * v.e + (R - v.r / 2) = A * v.e + R - (v.a * v.e + v.r) / 2 by ring] at this
    linarith
  have h2 : ∀ z : ℝ, |z / 2| = |z| / 2 := fun z => by rw [abs_div]; norm_num
  have t₂ := abs_sub_abs_le_abs_sub (A * v.e + R) ((v.a * v.e + v.r) / 2)
  have t₃ := abs_sub_abs_le_abs_sub R (v.r / 2)
  rw [h2] at t₂ t₃
  refine ⟨b.rnd_double _, b.rnd_double _, b.rnd_double _, n.e, ?_, ?_⟩
  · change |A * v.e + R| ≤ _
    norm_num at ηs ⊢; linarith
  · change |P + (A * v.e + R) - artanh x| + U * (|R| + |A * v.e + R|) ≤ _
    have t := abs_add_le ((P - v.p / 2) + (A * v.e + R - (v.a * v.e + v.r) / 2)) ((v.p + (v.a * v.e + v.r) - 2 * artanh x) / 2)
    rw [show (P - v.p / 2) + (A * v.e + R - (v.a * v.e + v.r) / 2) + (v.p + (v.a * v.e + v.r) - 2 * artanh x) / 2
      = P + (A * v.e + R) - artanh x by ring, h2] at t
    have t' := abs_add_le (P - v.p / 2) (A * v.e + R - (v.a * v.e + v.r) / 2)
    have : U * (|R| + |A * v.e + R|) ≤ U * ((|v.r| + |v.a * v.e + v.r|) / 2 + 4 * η) :=
      mul_le_mul_of_nonneg_left (by linarith) U₀.le
    have : U * (4 * η) ≤ η := by rw [hU]; linarith
    have := abs_nonneg (v.p + (v.a * v.e + v.r) - 2 * artanh x)
    norm_num at ηs err ⊢; linarith

/-! ## In a call -/

/-- What a call of a quick kernel needs: a double x, the constants of its decision, a bound of at least `B` for the kernel's
pair, and for its parts the limit that leaves room for the error `E`. -/
structure QuickUse (o : Out) (x : ℚ) (lo hi margin qBound limit B E : ℝ) : Prop where
  consts : QuickConsts o lo hi margin
  double : IsDouble (x : ℝ)
  bound : B ≤ qBound
  limit : o.Dyadic → limit ≤ 1 / 2 - 1.0002 * (E * o.factor) - 1.01 / 2 ^ 41

/-- The answer `s`, from the pair or from the parts. -/
def Build.QuickAnswers (b : Build) (o : Out) (inside : Bool) (lo hi margin qBound limit : ℝ) (v : QuickParts ℝ) (s : Stored) : Prop :=
  b.ddAnswer o inside lo hi margin (b.quickPair o (b.pairOf v)) qBound = some s ∨ b.partsAnswer o inside limit v = some s

theorem QuickUse.answer {c : Call} {o : Out} {inside : Bool} (hin : inside = true → o.Holds c.y) (narrow : c.exact = none → c.Narrow o)
    {b : Build} {x : ℚ} {lo hi margin qMargin qBound limit B E L : ℝ} (hd : DdConsts o lo hi margin)
    (h : QuickUse o x lo hi qMargin qBound limit B E) {v : QuickParts ℝ} (near : v.Near c.y E L)
    (h₁ : 5.01 * U * L + 1e-50 ≤ B) (h₂ : E + 1e-50 ≤ 1.2 * B) {s : Stored}
    (hs : b.QuickAnswers o inside lo hi qMargin qBound limit v s) :
    ∃ a : Attempt, a.Proved o c.y ∧ (c.exact = none → o.Resolves c.steps c.y)
      ∧ ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s := by
  have ηs : 10 * η ≤ 1e-50 := by have := η_le_200; norm_num at this ⊢; linarith
  have hη := η_pos
  have hB := h.bound
  exact quick_kernel_answer hin narrow b h.consts hd.lo_le hd.hi_ge near (by linarith) ((near.pair b).trans (by linarith)) h.limit hs

end Libq
