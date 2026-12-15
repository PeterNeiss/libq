module

public import Libq.SinCos

/-!
# tan: the quotient, and the integer path

`tan_quotient` and `trig_core` (include/q/math/detail/cores.hpp). On every tier tan is a quotient of sin and cos, each a
little off: `tan_quot` says how far that moves it, and `tan_move` how far an error of the argument does.
-/

@[expose] public section

namespace Libq
open Real

/-! ## Quotients and arguments -/

/-- A quotient of sin and cos, each within `e`: off by `e·(1 + |t|)²` and a little. -/
theorem tan_quot {s c S C e : ℝ} (h₁ : S ^ 2 + C ^ 2 = 1) (hs : |s - S| ≤ e) (hc : |c - C| ≤ e) (c₀ : c ≠ 0)
    (small : e * (1 + |s / c|) ≤ 1 / 1000) :
    C ≠ 0 ∧ |s / c - S / C| ≤ 1.004 * (e * (1 + |s / c|) ^ 2) ∧ 0.998 ≤ |c| * (1 + |s / c|)
      ∧ 1 + |s / c| ≤ 1.01 * (1 + |S / C|) := by
  have e₀ : 0 ≤ e := (abs_nonneg _).trans hs
  have ca : 0 < |c| := abs_pos.2 c₀
  set t := s / c with ht
  have t₀ := abs_nonneg t
  have tc : |c| * |t| = |s| := by rw [ht, abs_div]; field_simp
  -- |S| + |C| is at least 1
  have one : 1 ≤ |S| + |C| := by
    have := abs_nonneg S; have := abs_nonneg C
    rw [← sq_abs S, ← sq_abs C] at h₁
    nlinarith
  have S₁ : |S| ≤ |s| + e := by
    calc |S| = |s - (s - S)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have C₁ : |C| ≤ |c| + e := by
    calc |C| = |c - (c - C)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have C₂ : |c| ≤ |C| + e := by
    calc |c| = |C + (c - C)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have e₁ : e ≤ 1 / 1000 := by nlinarith
  have wide : 0.998 ≤ |c| * (1 + |t|) := by rw [mul_add, mul_one, tc]; linarith
  have e₂ : 998 * e ≤ |c| := by
    have : 998 * e * (1 + |t|) ≤ |c| * (1 + |t|) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have Cp : 0 < |C| := by linarith
  have hC : C ≠ 0 := abs_pos.1 Cp
  set T := S / C with hT
  have TC : |C| * |T| = |S| := by rw [hT, abs_div]; field_simp
  set D := |t - T| with hD
  have D₀ : 0 ≤ D := abs_nonneg _
  have D₁ : D * |c| ≤ e * (1 + |T|) := by
    have id : (t - T) * c * C = (s - S) * C - S * (c - C) := by rw [ht, hT]; field_simp; ring
    have : D * |c| * |C| ≤ e * (1 + |T|) * |C| := by
      rw [hD, ← abs_mul, ← abs_mul, id]
      calc _ ≤ |(s - S) * C| + |S * (c - C)| := abs_sub _ _
        _ ≤ e * |C| + |S| * e := by rw [abs_mul, abs_mul]; gcongr
        _ = _ := by rw [← TC]; ring
    exact le_of_mul_le_mul_right this Cp
  have T₁ : |T| ≤ |t| + D := by
    calc |T| = |t - (t - T)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have T₂ : |t| ≤ |T| + D := by
    calc |t| = |T + (t - T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have D₂ : D * (997 * |c|) ≤ 998 * (e * (1 + |t|)) := by
    have : e * |T| ≤ e * (|t| + D) := by gcongr
    have : D * (998 * e) ≤ D * |c| := by gcongr
    linarith
  refine ⟨hC, ?_, wide, ?_⟩
  · have a : D * (997 * |c|) * (1 + |t|) ≤ 998 * (e * (1 + |t|)) * (1 + |t|) := by gcongr
    have b : D * 0.998 ≤ D * (|c| * (1 + |t|)) := by gcongr
    have : 0 ≤ e * (1 + |t|) ^ 2 := by positivity
    nlinarith
  · have a : D * (997 * |c|) * (1 + |t|) ≤ 998 * (e * (1 + |t|)) * (1 + |t|) := by gcongr
    have b : D * 0.998 ≤ D * (|c| * (1 + |t|)) := by gcongr
    have c' : e * (1 + |t|) * (1 + |t|) ≤ 1 / 1000 * (1 + |t|) := by gcongr
    have : D ≤ 0.00101 * (1 + |t|) := by nlinarith
    linarith

/-- tan moves by the argument's error times `1 + tan²`, where that is small. -/
theorem tan_move {x y : ℝ} (hc : cos x ≠ 0) (h : |y - x| * (1 + |tan x|) ≤ 1 / 256) :
    cos y ≠ 0 ∧ |tan y - tan x| ≤ 1.01 * (|y - x| * (1 + tan x ^ 2)) := by
  set d := y - x with hd
  have ey : y = x + d := by rw [hd]; ring
  have d₀ := abs_nonneg d
  have T₀ := abs_nonneg (tan x)
  have d₁ : |d| ≤ 1 / 256 := by nlinarith
  have dT : |d| * |tan x| ≤ 1 / 256 := by nlinarith
  have sd : |sin d| ≤ |d| := abs_sin_le_abs
  have cd : 1 - d ^ 2 / 2 ≤ cos d := one_sub_sq_div_two_le_cos
  have dd : d ^ 2 ≤ 1 / 65536 := by rw [← sq_abs]; nlinarith
  set κ := cos d - tan x * sin d with hκ
  have k₁ : 0.995 ≤ κ := by
    have : |tan x * sin d| ≤ 1 / 256 := by
      rw [abs_mul]; calc _ ≤ |tan x| * |d| := by gcongr
        _ ≤ _ := by linarith
    have := le_abs_self (tan x * sin d)
    rw [hκ]; norm_num at *; linarith
  have k₀ : 0 < κ := by linarith
  have cy : cos y = cos x * κ := by rw [ey, cos_add, hκ, tan_eq_sin_div_cos]; field_simp
  have hy : cos y ≠ 0 := by rw [cy]; exact mul_ne_zero hc k₀.ne'
  refine ⟨hy, ?_⟩
  have one : (1 + tan x ^ 2) * cos x ^ 2 = 1 := by
    rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq x]
  have e : tan y - tan x = sin d * (1 + tan x ^ 2) / κ := by
    have s : sin y * cos x - cos y * sin x = sin d := by rw [hd, sin_sub]
    have : tan y - tan x = sin d / (cos x * cos y) := by
      rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, ← s]; field_simp
    rw [this, cy, div_eq_div_iff (by positivity) k₀.ne']
    calc sin d * κ = sin d * κ * ((1 + tan x ^ 2) * cos x ^ 2) := by rw [one, mul_one]
      _ = _ := by ring
  have p : 0 ≤ 1 + tan x ^ 2 := by positivity
  rw [e, abs_div, abs_mul, abs_of_nonneg p, abs_of_pos k₀, div_le_iff₀ k₀]
  have q : 0 ≤ |d| * (1 + tan x ^ 2) := by positivity
  calc _ ≤ |d| * (1 + tan x ^ 2) := by gcongr
    _ ≤ _ := by nlinarith

/-! ## The integer path -/

/-- `t` at scale `2^S` within `err` units: past 2^62 units at a coarser scale. -/
def coarse (t : ℤ) (S err : ℕ) : Approx :=
  let sh : ℕ := err.size - 62
  if sh = 0 then ⟨t, S, err⟩ else ⟨nearDiv t (2 ^ sh), (S : ℤ) - (sh : ℤ), err / 2 ^ sh + 2⟩

theorem coarse_spec {t : ℤ} {S err : ℕ} {y : ℝ} (h : |y * 2 ^ S - t| ≤ err - 1) :
    (coarse t S err).Holds y ∧ (coarse t S err).error ≠ 2 ^ 64 - 1
      ∧ 2 * ((coarse t S err).error : ℝ) * 2 ^ (-(coarse t S err).scale) ≤ 2.001 * err * 2 ^ (-(S : ℤ)) := by
  set Z : ℝ := 2 ^ S with hZ
  have Z₀ : 0 < Z := by positivity
  have Zz : (2 : ℝ) ^ (S : ℤ) = Z := zpow_natCast _ _
  have Zi : (2 : ℝ) ^ (-(S : ℤ)) = 1 / Z := by rw [zpow_neg, Zz, one_div]
  have e₀ : (0 : ℝ) ≤ err := by positivity
  unfold coarse
  dsimp only
  split_ifs with sh
  · refine ⟨?_, ?_, ?_⟩
    · unfold Approx.Holds; dsimp only; rw [Zz]; linarith
    · have : err < 2 ^ err.size := Nat.lt_size_self _
      have : 2 ^ err.size ≤ 2 ^ 62 := Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp only; omega
    · dsimp only; gcongr; norm_num
  · set k := err.size - 62 with hk
    have top : err < 2 ^ 62 * 2 ^ k := by
      rw [← pow_add, show 62 + k = err.size by omega]; exact Nat.lt_size_self _
    have low : 2 ^ 61 * 2 ^ k ≤ err := by rw [← pow_add]; exact Nat.lt_size.1 (by omega)
    set n : ℕ := 2 ^ k with hn
    have n₀ : 0 < n := by positivity
    have nr : (0 : ℝ) < n := by exact_mod_cast n₀
    have sc : (2 : ℝ) ^ ((S : ℤ) - k) = Z / n := by
      rw [zpow_sub₀ (by norm_num), Zz, hn]; push_cast; rw [zpow_natCast]
    have sc' : (2 : ℝ) ^ (-((S : ℤ) - k)) = n / Z := by rw [zpow_neg, sc, inv_div]
    have d₁ : (err : ℝ) ≤ (err / n : ℕ) * n + n := by exact_mod_cast (Nat.lt_div_mul_add (a := err) n₀).le
    have d₂ : ((err / n : ℕ) : ℝ) * n ≤ err := by exact_mod_cast Nat.div_mul_le_self err n
    have v := nearDiv_err t n₀
    refine ⟨?_, ?_, ?_⟩
    · unfold Approx.Holds
      dsimp only
      rw [sc]; push_cast
      have a : |y * (Z / n) - t / n| * n ≤ err - 1 := by
        rw [← abs_of_pos nr, ← abs_mul, abs_of_pos nr]
        calc _ = |y * Z - t| := by congr 1; field_simp
          _ ≤ _ := h
      have : |y * (Z / n) - t / n| ≤ (err / n : ℕ) + 1 := by
        refine le_of_mul_le_mul_right ?_ nr
        linarith
      calc _ = |(y * (Z / n) - t / n) - (nearDiv t n - t / n)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    · dsimp only
      have : err / n < 2 ^ 62 := (Nat.div_lt_iff_lt_mul n₀).2 top
      omega
    · dsimp only
      rw [sc', Zi]; push_cast
      have low' : 2305843009213693952 * (n : ℝ) ≤ err := by exact_mod_cast low
      have : 2 * (((err / n : ℕ) : ℝ) + 2) * n ≤ 2.001 * err := by linarith
      calc _ = 2 * (((err / n : ℕ) : ℝ) + 2) * n * (1 / Z) := by ring
        _ ≤ _ := by gcongr

/-- `tan_quotient`: the quotient of sin and cos at scale `2^S`, each with its error; a stand-in past `2^KMax`, and no
result while cos may be 0. -/
def tanQuotient (S KMax : ℕ) (sn cs : ℤ) (es ec : ℕ) : Approx :=
  if cs.natAbs ≤ ec then ⟨0, S, 2 ^ 64 - 1⟩
  else if (cs.natAbs + ec) * 2 ^ KMax + es < sn.natAbs then
    ⟨if (sn < 0) ≠ (cs < 0) then -1 else 1, -(KMax + 2), 0⟩
  else
    let t := truncDiv (cs.sign * sn * 2 ^ S) cs.natAbs
    let a := t.natAbs / 2 ^ (S - 8) + 257
    coarse t S (a * a * (max es ec + 1) / 2 ^ 16 + 3)

/-- `trig_core::run<W>` for tan. -/
def tanCore (Mag KMax : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  let sn := trigCore Mag 0 x (W + KMax + 4)
  let cs := trigCore Mag 1 x (W + KMax + 4)
  tanQuotient (W + KMax + 14) KMax sn.value cs.value sn.error cs.error

/-- The code's bound `(M + 1)·a²/2^16` for `a` from `1 + |t|` in 1/256. -/
theorem units_bound {a M : ℕ} {t : ℝ} (t₀ : 0 ≤ t) (M₁ : (M : ℝ) ≤ 20) (a₁ : 256 * (1 + t) ≤ a) (a₂ : (a : ℝ) ≤ 256 * (1.004 + t)) :
    (M + 1) * (1 + t) ^ 2 ≤ ((a * a * (M + 1) / 2 ^ 16 : ℕ) : ℝ) + 1
      ∧ ((a * a * (M + 1) / 2 ^ 16 : ℕ) : ℝ) ≤ 21.2 * (1 + t) ^ 2 := by
  have h := Nat.lt_div_mul_add (a := a * a * (M + 1)) (b := 2 ^ 16) (by norm_num)
  have h' := Nat.div_mul_le_self (a * a * (M + 1)) (2 ^ 16)
  set N := a * a * (M + 1) / 2 ^ 16
  have h : (a : ℝ) * a * (M + 1) ≤ N * 65536 + 65536 := by exact_mod_cast h.le
  have h' : (N : ℝ) * 65536 ≤ a * a * (M + 1) := by exact_mod_cast h'
  constructor
  · have : (256 * (1 + t)) * (256 * (1 + t)) * (M + 1) ≤ (a : ℝ) * a * (M + 1) := by gcongr
    linarith only [h, this]
  · have : (a : ℝ) * a * (M + 1) ≤ (256 * (1.004 + t)) * (256 * (1.004 + t)) * (20 + 1) := by gcongr
    have sq : (1.004 + t) ^ 2 ≤ 1.0081 * (1 + t) ^ 2 := by nlinarith only [t₀]
    linarith only [h', this, sq, sq_nonneg (1 + t)]

set_option maxHeartbeats 1000000 in
/-- What `tan_quotient` gives for sin and cos of `y`. -/
theorem tanQuotient_spec {S KMax : ℕ} (hS : 30 + KMax ≤ S) {sn cs : ℤ} {es ec : ℕ} (h₁ : es ≤ 20) (h₂ : ec ≤ 20) {y : ℝ}
    (hs : |sin y * 2 ^ S - sn| ≤ es) (hc : |cos y * 2 ^ S - cs| ≤ ec) :
    (tanQuotient S KMax sn cs es ec).error = 2 ^ 64 - 1 ∧ |cos y| * 2 ^ S ≤ 40
    ∨ tanQuotient S KMax sn cs es ec = ⟨1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ tan y
    ∨ tanQuotient S KMax sn cs es ec = ⟨-1, -(KMax + 2), 0⟩ ∧ tan y ≤ -2 ^ KMax
    ∨ (tanQuotient S KMax sn cs es ec).Holds (tan y) ∧ (tanQuotient S KMax sn cs es ec).error ≠ 2 ^ 64 - 1
      ∧ 2 * ((tanQuotient S KMax sn cs es ec).error : ℝ) * 2 ^ (-(tanQuotient S KMax sn cs es ec).scale)
        ≤ 51 * (1 + |tan y|) ^ 2 * 2 ^ (-(S : ℤ)) := by
  have E₁ : (es : ℝ) ≤ 20 := by exact_mod_cast h₁
  have E₂ : (ec : ℝ) ≤ 20 := by exact_mod_cast h₂
  have es₀ : (0 : ℝ) ≤ es := by positivity
  have ec₀ : (0 : ℝ) ≤ ec := by positivity
  set Z : ℝ := 2 ^ S with hZ
  set K : ℝ := 2 ^ KMax with hK
  have K₁ : 1 ≤ K := one_le_pow₀ (by norm_num)
  have ZK : 1073741824 * K ≤ Z := by
    calc 1073741824 * K = 2 ^ (30 + KMax) := by rw [pow_add]; norm_num; rfl
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have Z₀ : 0 < Z := by linarith
  have na : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := fun n => by rw [Nat.cast_natAbs, Int.cast_abs]
  have cosZ : |cos y| * Z = |cos y * Z| := by rw [abs_mul, abs_of_pos Z₀]
  have sinZ : |sin y| * Z = |sin y * Z| := by rw [abs_mul, abs_of_pos Z₀]
  unfold tanQuotient
  by_cases g₁ : cs.natAbs ≤ ec
  · -- cos may be 0
    rw [ite_eq_left g₁]
    left
    refine ⟨rfl, ?_⟩
    have : |(cs : ℝ)| ≤ ec := by rw [← na]; exact_mod_cast g₁
    rw [cosZ]
    calc |cos y * Z| = |(cos y * Z - cs) + cs| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  rw [ite_eq_right g₁]
  by_cases g₂ : (cs.natAbs + ec) * 2 ^ KMax + es < sn.natAbs
  · -- past 2^KMax
    rw [ite_eq_left g₂]
    right
    push Not at g₁
    have c₁ : (ec : ℝ) < |(cs : ℝ)| := by rw [← na]; exact_mod_cast g₁
    have s₁ : (|(cs : ℝ)| + ec) * K + es < |(sn : ℝ)| := by rw [← na, ← na, hK]; exact_mod_cast g₂
    have big : |cos y| * K ≤ |sin y| := by
      have a : |cos y| * Z ≤ |(cs : ℝ)| + ec := by
        rw [cosZ]
        calc |cos y * Z| = |(cos y * Z - cs) + cs| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by linarith
      have b : |(sn : ℝ)| - es ≤ |sin y| * Z := by
        rw [sinZ]
        have : |(sn : ℝ)| ≤ |sin y * Z| + |sin y * Z - sn| := by
          calc |(sn : ℝ)| = |sin y * Z - (sin y * Z - sn)| := by congr 1; ring
            _ ≤ _ := abs_sub _ _
        linarith
      have : |cos y| * K * Z ≤ |sin y| * Z := by
        calc _ = |cos y| * Z * K := by ring
          _ ≤ (|(cs : ℝ)| + ec) * K := by gcongr
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_right this Z₀
    have sn₀ : (es : ℝ) < |(sn : ℝ)| := by
      have : 0 ≤ (|(cs : ℝ)| + ec) * K := by positivity
      linarith
    -- the signs are those of sin and cos
    have cpos : (cs < 0 → cos y < 0) ∧ (¬cs < 0 → 0 < cos y) := by
      constructor <;> intro h
      · have h' : (cs : ℝ) < 0 := by exact_mod_cast h
        rw [abs_of_neg h'] at c₁
        have : cos y * Z < 0 := by linarith [(abs_le.1 hc).2]
        by_contra hc; push Not at hc; nlinarith
      · have h' : (0 : ℝ) ≤ cs := by exact_mod_cast not_lt.1 h
        rw [abs_of_nonneg h'] at c₁
        have : 0 < cos y * Z := by linarith [(abs_le.1 hc).1]
        by_contra hc; push Not at hc; nlinarith
    have spos : (sn < 0 → sin y < 0) ∧ (¬sn < 0 → 0 < sin y) := by
      constructor <;> intro h
      · have h' : (sn : ℝ) < 0 := by exact_mod_cast h
        rw [abs_of_neg h'] at sn₀
        have : sin y * Z < 0 := by linarith [(abs_le.1 hs).2]
        by_contra hc; push Not at hc; nlinarith
      · have h' : (0 : ℝ) ≤ sn := by exact_mod_cast not_lt.1 h
        rw [abs_of_nonneg h'] at sn₀
        have : 0 < sin y * Z := by linarith [(abs_le.1 hs).1]
        by_contra hc; push Not at hc; nlinarith
    rw [tan_eq_sin_div_cos]
    by_cases a : sn < 0 <;> by_cases b : cs < 0 <;> simp only [a, b, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      eq_iff_iff, iff_true, iff_false, true_and, and_true, Approx.mk.injEq]
    · left
      have := cpos.1 b; have := spos.1 a
      rw [abs_of_neg (cpos.1 b), abs_of_neg (spos.1 a)] at big
      rw [le_div_iff_of_neg (cpos.1 b)]; linarith
    · right; left
      have := cpos.2 b; have := spos.1 a
      rw [abs_of_pos (cpos.2 b), abs_of_neg (spos.1 a)] at big
      rw [div_le_iff₀ (cpos.2 b)]; linarith
    · right; left
      have := cpos.1 b; have := spos.2 a
      rw [abs_of_neg (cpos.1 b), abs_of_pos (spos.2 a)] at big
      rw [div_le_iff_of_neg (cpos.1 b)]; linarith
    · left
      have := cpos.2 b; have := spos.2 a
      rw [abs_of_pos (cpos.2 b), abs_of_pos (spos.2 a)] at big
      rw [le_div_iff₀ (cpos.2 b)]; linarith
  · -- the quotient
    rw [ite_eq_right g₂]
    right; right; right
    push Not at g₁ g₂
    have c₁ : (ec : ℝ) < |(cs : ℝ)| := by rw [← na]; exact_mod_cast g₁
    have s₁ : |(sn : ℝ)| ≤ (|(cs : ℝ)| + ec) * K + es := by rw [← na, ← na, hK]; exact_mod_cast g₂
    have c₀ : (cs : ℝ) ≠ 0 := abs_pos.1 (by linarith)
    have ci : cs ≠ 0 := by exact_mod_cast c₀
    -- sin and cos as reals
    have one : 1 ≤ |sin y| + |cos y| := by
      have h := sin_sq_add_cos_sq y
      rw [← sq_abs (sin y), ← sq_abs (cos y)] at h
      have := abs_nonneg (sin y); have := abs_nonneg (cos y)
      nlinarith
    have S₁ : |sin y| * Z ≤ |(sn : ℝ)| + 20 := by
      rw [sinZ]
      calc |sin y * Z| = |(sin y * Z - sn) + sn| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have C₁ : |cos y| * Z ≤ |(cs : ℝ)| + 20 := by
      rw [cosZ]
      calc |cos y * Z| = |(cos y * Z - cs) + cs| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have S₂ : |(sn : ℝ)| ≤ Z + 20 := by
      have : |sin y| * Z ≤ 1 * Z := by gcongr; exact abs_sin_le_one y
      rw [sinZ] at this
      calc |(sn : ℝ)| = |sin y * Z - (sin y * Z - sn)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    have C₂ : |(cs : ℝ)| ≤ Z + 20 := by
      have : |cos y| * Z ≤ 1 * Z := by gcongr; exact abs_cos_le_one y
      rw [cosZ] at this
      calc |(cs : ℝ)| = |cos y * Z - (cos y * Z - cs)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    have far : 536870000 ≤ |(cs : ℝ)| := by
      have a : Z ≤ (|sin y| + |cos y|) * Z := by nlinarith
      have b : (ec : ℝ) * K ≤ 20 * K := by gcongr
      have c : |(cs : ℝ)| ≤ |(cs : ℝ)| * K := by nlinarith [abs_nonneg (cs : ℝ)]
      have d : 1073741824 * K ≤ (2 * |(cs : ℝ)| + 80) * K := by linarith
      have := le_of_mul_le_mul_right d (by linarith)
      linarith
    -- the quotient's error
    set M : ℕ := max es ec with hM
    have M₁ : (M : ℝ) ≤ 20 := by exact_mod_cast max_le h₁ h₂
    have M₀ : (0 : ℝ) ≤ M := by positivity
    have Me : (es : ℝ) ≤ M := by exact_mod_cast le_max_left es ec
    have Mc : (ec : ℝ) ≤ M := by exact_mod_cast le_max_right es ec
    have scaled : ∀ (n : ℤ) (v m : ℝ), |v * Z - n| ≤ m → m ≤ M → |(n : ℝ) / Z - v| ≤ M / Z := fun n v m h h' => by
      have : (n : ℝ) / Z - v = -(v * Z - n) / Z := by field_simp; ring
      rw [this, abs_div, abs_neg, abs_of_pos Z₀]; gcongr; exact h.trans h'
    have q : (sn : ℝ) / Z / (cs / Z) = sn / cs := by field_simp
    set τ := (sn : ℝ) / cs with hτ
    have τ₀ := abs_nonneg τ
    have τc : |τ| * |(cs : ℝ)| = |(sn : ℝ)| := by rw [hτ, abs_div]; field_simp
    have small : (M : ℝ) / Z * (1 + |(sn : ℝ) / Z / (cs / Z)|) ≤ 1 / 1000 := by
      rw [q, div_mul_eq_mul_div, div_le_iff₀ Z₀]
      have : M * (1 + |τ|) * |(cs : ℝ)| ≤ 1 / 1000 * Z * |(cs : ℝ)| := by
        calc _ = M * (|(cs : ℝ)| + |(sn : ℝ)|) := by rw [← τc]; ring
          _ ≤ 20 * ((Z + 20) + (Z + 20)) := by gcongr
          _ ≤ 1 / 1000 * Z * 536870000 := by linarith
          _ ≤ _ := by gcongr
      exact le_of_mul_le_mul_right this (by linarith)
    obtain ⟨hC, near, -, up⟩ := tan_quot (sin_sq_add_cos_sq y) (scaled sn _ _ hs Me) (scaled cs _ _ hc Mc)
      (div_ne_zero c₀ Z₀.ne') small
    rw [q, ← tan_eq_sin_div_cos] at near up
    -- the division
    have t₁ := truncDiv_err (cs.sign * sn * 2 ^ S) (d := cs.natAbs) (Int.natAbs_pos.2 ci)
    set t := truncDiv (cs.sign * sn * 2 ^ S) cs.natAbs with ht
    have quot : ((cs.sign * sn * 2 ^ S : ℤ) : ℝ) / ((cs.natAbs : ℕ) : ℝ) = τ * Z := by
      have : ((cs.sign : ℤ) : ℝ) * |(cs : ℝ)| = cs := by exact_mod_cast Int.sign_mul_abs cs
      have sq : ((cs.sign : ℤ) : ℝ) * ((cs.sign : ℤ) : ℝ) = 1 := by
        rcases lt_or_gt_of_ne ci with h | h
        · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
        · rw [Int.sign_eq_one_of_pos h]; norm_num
      have ca : |(cs : ℝ)| = cs.sign * cs := by
        calc |(cs : ℝ)| = ((cs.sign : ℤ) : ℝ) * ((cs.sign : ℤ) : ℝ) * |(cs : ℝ)| := by rw [sq, one_mul]
          _ = cs.sign * (((cs.sign : ℤ) : ℝ) * |(cs : ℝ)|) := by ring
          _ = _ := by rw [this]
      have s₀ : ((cs.sign : ℤ) : ℝ) ≠ 0 := fun h => by rw [h] at sq; norm_num at sq
      rw [na, ca, hτ, hZ]; push_cast; field_simp
    rw [quot] at t₁
    have τZ : |τ * Z| = |τ| * Z := by rw [abs_mul, abs_of_pos Z₀]
    have t₂ : |τ| * Z ≤ |(t : ℝ)| + 1 := by
      rw [← τZ]
      calc |τ * Z| = |t - (t - τ * Z)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    have t₃ : |(t : ℝ)| ≤ |τ| * Z + 1 := by
      rw [← τZ]
      calc |(t : ℝ)| = |(t - τ * Z) + τ * Z| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    -- 1 + |t| in 1/256
    set P : ℕ := 2 ^ (S - 8) with hP
    have PZ : (P : ℝ) * 256 = Z := by
      rw [hP, hZ, show S = S - 8 + 8 by omega, pow_add]; push_cast; norm_num
    have P₁ : (4194304 : ℝ) ≤ P := by linarith
    have Pn : 0 < P := by positivity
    set a : ℕ := t.natAbs / P + 257 with ha
    have a₁ : 256 * (1 + |τ|) ≤ a := by
      have h := Nat.lt_div_mul_add (a := t.natAbs) Pn
      have h : t.natAbs + 1 ≤ t.natAbs / P * P + P := h
      have h : |(t : ℝ)| + 1 ≤ ((t.natAbs / P : ℕ) : ℝ) * P + P := by rw [← na]; exact_mod_cast h
      rw [ha]; push_cast
      have : 256 * |τ| * P ≤ (((t.natAbs / P : ℕ) : ℝ) + 1) * P := by
        calc 256 * |τ| * P = |τ| * Z := by rw [← PZ]; ring
          _ ≤ _ := by linarith
      have := le_of_mul_le_mul_right this (by linarith)
      linarith
    have a₂ : (a : ℝ) ≤ 256 * (1.004 + |τ|) := by
      have h := Nat.div_mul_le_self t.natAbs P
      have h : ((t.natAbs / P : ℕ) : ℝ) * P ≤ |(t : ℝ)| := by rw [← na]; exact_mod_cast h
      rw [ha]; push_cast
      have : ((t.natAbs / P : ℕ) : ℝ) * P ≤ (256 * |τ| + 0.001) * P := by
        calc _ ≤ |τ| * Z + 1 := h.trans t₃
          _ ≤ _ := by rw [← PZ]; linarith
      have := le_of_mul_le_mul_right this (by linarith)
      linarith
    set N : ℕ := a * a * (M + 1) / 2 ^ 16 with hN
    set X := (1 + |τ|) ^ 2 with hX
    have X₁ : 1 ≤ X := by rw [hX]; nlinarith
    obtain ⟨N₁, N₂⟩ : (M + 1) * X ≤ N + 1 ∧ (N : ℝ) ≤ 21.2 * X := units_bound τ₀ M₁ a₁ a₂
    have U₁ : X ≤ 1.0201 * (1 + |tan y|) ^ 2 := by
      calc X ≤ (1.01 * (1 + |tan y|)) ^ 2 := by rw [hX]; gcongr
        _ = _ := by ring
    -- the error of t
    have err : |tan y * Z - t| ≤ N + 2 := by
      have : |τ - tan y| * Z ≤ 1.004 * (M * X) := by
        calc _ ≤ 1.004 * (M / Z * X) * Z := by gcongr
          _ = _ := by field_simp
      have MX : 0.004 * (M * X) ≤ X := by
        have : M * X ≤ 20 * X := by gcongr
        linarith
      calc |tan y * Z - t| = |-((τ - tan y) * Z) - (t - τ * Z)| := by congr 1; ring
        _ ≤ |τ - tan y| * Z + |t - τ * Z| := (abs_sub _ _).trans (by rw [abs_neg, abs_mul, abs_of_pos Z₀])
        _ ≤ _ := by linarith
    obtain ⟨o₁, o₂, o₃⟩ := coarse_spec (t := t) (S := S) (err := N + 3) (y := tan y) (by push_cast; linarith)
    refine ⟨o₁, o₂, o₃.trans ?_⟩
    have : 2.001 * ((N + 3 : ℕ) : ℝ) ≤ 51 * (1 + |tan y|) ^ 2 := by
      push_cast; linarith only [N₂, U₁, X₁]
    gcongr

end Libq
