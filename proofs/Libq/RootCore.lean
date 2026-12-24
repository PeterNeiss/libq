module

public import Libq.Roots
public import Libq.PowCall

/-!
# The roots' integer core

`sqrt_core` and `cbrt_core` (include/q/math/detail/cores.hpp): the floor of the root of an exact fraction, so within one
unit at every precision. One unit at four times the start precision is enough wherever a fast tier decides.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `sqrt_core::run<W>` for `x ≥ 0`, with `sqrt_exact_q`; and `exact`, where the root is rational. -/
def sqrtCore (x : ℚ) (W : ℕ) : Approx :=
  ⟨((iroot 2 (x.num.natAbs * x.den * 2 ^ (2 * (W + 2))) / x.den : ℕ) : ℤ), (W + 2 : ℕ), 1⟩
def sqrtExact (x : ℚ) : Option ℚ :=
  let s := iroot 2 (x.num.natAbs * x.den)
  if s * s = x.num.natAbs * x.den then some (s / x.den) else none

/-- `cbrt_core::run<W>` and `exact`. -/
def cbrtCore (x : ℚ) (W : ℕ) : Approx :=
  let y := iroot 3 (x.num.natAbs * x.den * x.den * 2 ^ (3 * (W + 2))) / x.den
  ⟨if x.num < 0 then -(y : ℤ) else y, (W + 2 : ℕ), 1⟩
def cbrtExact (x : ℚ) : Option ℚ :=
  let c := iroot 3 (x.num.natAbs * x.den * x.den)
  if c * c * c = x.num.natAbs * x.den * x.den then some ((if x.num < 0 then -(c : ℚ) else c) / x.den) else none

/-! ## ∛ -/

/-- The real cube root, of either sign. -/
noncomputable def cbrt (x : ℝ) : ℝ := if 0 ≤ x then x ^ ((3 : ℝ)⁻¹) else -(-x) ^ ((3 : ℝ)⁻¹)

theorem cbrt_cube (x : ℝ) : cbrt x ^ 3 = x := by
  unfold cbrt
  split_ifs with h
  · exact_mod_cast rpow_inv_natCast_pow h (n := 3) (by norm_num)
  · have : ((-x) ^ ((3 : ℝ)⁻¹)) ^ 3 = -x := by exact_mod_cast rpow_inv_natCast_pow (by linarith : 0 ≤ -x) (n := 3) (by norm_num)
    rw [neg_pow, this]; ring

theorem cube_inj {a c : ℝ} (h : a ^ 3 = c ^ 3) : a = c := (Odd.strictMono_pow (by decide : Odd 3)).injective h
theorem cube_lt {a c : ℝ} (h : a ^ 3 < c ^ 3) : a < c := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.1 h
theorem cube_le {a c : ℝ} (h : a ^ 3 ≤ c ^ 3) : a ≤ c := (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.1 h
theorem cbrt_eq {x t : ℝ} (h : t ^ 3 = x) : cbrt x = t := cube_inj (by rw [cbrt_cube, h])
theorem cbrt_neg (x : ℝ) : cbrt (-x) = -cbrt x := cbrt_eq (by rw [neg_pow, cbrt_cube]; ring)
theorem cbrt_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ cbrt x := cube_le (by rw [cbrt_cube]; simpa using h)
theorem cbrt_zero : cbrt 0 = 0 := cbrt_eq (by norm_num)
theorem cbrt_abs (x : ℝ) : |cbrt x| = cbrt |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (cbrt_nonneg h)]
  · have := cbrt_nonneg (neg_nonneg.2 h)
    rw [cbrt_neg] at this
    rw [abs_of_nonpos h, cbrt_neg, abs_of_nonpos (by linarith)]

/-! ## The core is within its unit -/

/-- The floor of a root, divided by the denominator: the floor of the whole. -/
theorem floor_root {N n r d : ℕ} (hN : N ≠ 0) (h : IsRoot N n r) (hd : 0 < d) {t : ℝ} (t₀ : 0 ≤ t) (ht : (t * d) ^ N = n) :
    ((r / d : ℕ) : ℝ) ≤ t ∧ t < ((r / d : ℕ) : ℝ) + 1 := by
  have d₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have td : 0 ≤ t * d := by positivity
  have h₁ : (r : ℝ) ≤ t * d := by
    by_contra hc
    push Not at hc
    have h' : (t * d) ^ N < (r : ℝ) ^ N := pow_lt_pow_left₀ hc td hN
    rw [ht] at h'
    have : n < r ^ N := by exact_mod_cast h'
    have := h.1; omega
  have h₂ : t * d < r + 1 := by
    by_contra hc
    push Not at hc
    have : ((r : ℝ) + 1) ^ N ≤ (t * d) ^ N := pow_le_pow_left₀ (by positivity) hc N
    rw [ht] at this
    have : (r + 1) ^ N ≤ n := by exact_mod_cast this
    have := h.2; omega
  have q₁ : ((r / d : ℕ) : ℝ) * d ≤ r := by exact_mod_cast Nat.div_mul_le_self r d
  have q₂ : (r : ℝ) + 1 ≤ (((r / d : ℕ) : ℝ) + 1) * d := by
    have := Nat.lt_div_mul_add (a := r) (b := d) hd
    have : r + 1 ≤ (r / d + 1) * d := by rw [add_mul, one_mul]; omega
    exact_mod_cast this
  constructor
  · exact le_of_mul_le_mul_right (q₁.trans h₁) d₀
  · exact lt_of_mul_lt_mul_right (lt_of_lt_of_le h₂ q₂) d₀.le

theorem num_den (x : ℚ) : ((x.num.natAbs : ℕ) : ℝ) = |(x : ℝ)| * x.den := by
  have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  rw [Nat.cast_natAbs, Int.cast_abs]
  conv_rhs => rw [Rat.cast_def x, abs_div, abs_of_pos d₀]
  field_simp

theorem sqrtCore_holds {x : ℚ} (hx : 0 ≤ x) (W : ℕ) : (sqrtCore x W).Holds (√x) := by
  have x₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have key : (√x * 2 ^ (W + 2) * x.den) ^ 2 = ((x.num.natAbs * x.den * 2 ^ (2 * (W + 2)) : ℕ) : ℝ) := by
    push_cast
    rw [num_den, abs_of_nonneg x₀, mul_pow, mul_pow, sq_sqrt x₀, ← pow_mul, mul_comm (W + 2) 2]; ring
  obtain ⟨h₁, h₂⟩ := floor_root (by norm_num) (iroot_spec (.inl rfl) _) x.den_pos (by positivity) key
  unfold sqrtCore Approx.Holds
  dsimp only
  generalize iroot 2 _ / x.den = q at *
  rw [zpow_natCast, abs_le, Int.cast_natCast]; push_cast
  constructor <;> linarith

theorem cbrtCore_holds (x : ℚ) (W : ℕ) : (cbrtCore x W).Holds (cbrt x) := by
  have c₀ := cbrt_nonneg (abs_nonneg (x : ℝ))
  have key : (cbrt |(x : ℝ)| * 2 ^ (W + 2) * x.den) ^ 3
      = ((x.num.natAbs * x.den * x.den * 2 ^ (3 * (W + 2)) : ℕ) : ℝ) := by
    push_cast
    rw [num_den, mul_pow, mul_pow, cbrt_cube, ← pow_mul, mul_comm (W + 2) 3]; ring
  obtain ⟨h₁, h₂⟩ := floor_root (by norm_num) (iroot_spec (.inr rfl) _) x.den_pos (by positivity) key
  unfold cbrtCore Approx.Holds
  dsimp only
  generalize iroot 3 _ / x.den = q at *
  rw [zpow_natCast, abs_le]
  split_ifs with h
  · have xn : (x : ℝ) < 0 := by exact_mod_cast Rat.num_neg.1 h
    rw [abs_of_neg xn, cbrt_neg] at h₁ h₂
    push_cast; constructor <;> linarith
  · have xn : (0 : ℝ) ≤ x := by exact_mod_cast Rat.num_nonneg.1 (not_lt.1 h)
    rw [abs_of_nonneg xn] at h₁ h₂
    push_cast; constructor <;> linarith

/-! ## The exact results -/

theorem sqrtExact_spec {x r : ℚ} (hx : 0 ≤ x) (h : sqrtExact x = some r) : √x = r := by
  have x₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  unfold sqrtExact at h
  dsimp only at h
  set s := iroot 2 (x.num.natAbs * x.den)
  split_ifs at h with hs
  rw [Option.some.injEq] at h
  have e : (s : ℝ) * s = |(x : ℝ)| * x.den * x.den := by rw [← num_den]; exact_mod_cast hs
  rw [abs_of_nonneg x₀] at e
  rw [← h]; push_cast
  have : (x : ℝ) = (s / x.den) ^ 2 := by field_simp; linarith
  rw [this, sqrt_sq (by positivity)]

theorem cbrtExact_spec {x r : ℚ} (h : cbrtExact x = some r) : cbrt x = r := by
  have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  unfold cbrtExact at h
  dsimp only at h
  set s := iroot 3 (x.num.natAbs * x.den * x.den)
  split_ifs at h with hs <;> rw [Option.some.injEq] at h
  all_goals
    have e : (s : ℝ) * s * s = |(x : ℝ)| * x.den * x.den * x.den := by rw [← num_den]; exact_mod_cast hs
    refine cbrt_eq ?_
    rw [← h]; push_cast; rw [div_pow]
  · next c =>
    have xn : (x : ℝ) < 0 := by exact_mod_cast Rat.num_neg.1 c
    rw [abs_of_neg xn] at e
    field_simp; linarith
  · next c =>
    have xn : (0 : ℝ) ≤ x := by exact_mod_cast Rat.num_nonneg.1 (not_lt.1 c)
    rw [abs_of_nonneg xn] at e
    field_simp; linarith

/-! ## The frame -/

/-- **Determinism** of a function whose core is within one unit at every precision: 4W bits decide where a tier does, if the
double tier's bound leaves a small part of the value's last bit. -/
theorem rootLike_determinism {c : Call} {o : Out} {run : ℕ → Approx} {W extra : ℕ} {quick : ℕ → Quick}
    (hs : c.steps = steps run quick (precisions W extra)) (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    (core : ∀ V, (run V).Holds c.y ∧ (run V).error = 1 ∧ (run V).scale = (V + 2 : ℕ))
    (exact_eq : ∀ r, c.exact = some r → c.y = r)
    (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (ho : dbl = true → o.Small) (away : dbl = true → c.exact = none → 1 / 2 ^ 64 ≤ |c.y|) {value bound : Build → ℝ}
    (kernel : dbl = true → ∀ b, KernelResult (value b) (bound b) c.y
      ∧ |value b - c.y| + 0.075 * (U * |value b|) ≤ 5 / 4 * bound b)
    {dd : Bool} {lo hi margin : ℝ} (hd : dd = true → DdConsts o lo hi margin) {ddv : Build → Bool → DD ℝ}
    {ddb : Build → Bool → ℝ} (ddk : dd = true → ∀ b full, DdResult (ddv b full) (ddb b full) c.y)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, c.tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (value b) (bound b)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o false lo hi margin (ddv b full) (ddb b full) = some s))
    (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  obtain ⟨hh, er, sc⟩ := core (4 * W)
  have step : (⟨run (4 * W), (quick (4 * W)).quick, (quick (4 * W)).K, (quick (4 * W)).Q, (quick (4 * W)).shift, false⟩ : Step)
      ∈ c.steps := by rw [hs]; exact List.mem_map.2 ⟨4 * W, by unfold precisions; simp, rfl⟩
  have ne : (run (4 * W)).error ≠ 2 ^ 64 - 1 := by rw [er]; norm_num
  -- the width of its interval, against the notch and alone
  have w₁ : 2 * ((run (4 * W)).error : ℝ) * 2 ^ (-(run (4 * W)).scale) * o.factor ≤ 1 / 2 ^ 58 := by
    rw [er, sc]
    calc _ ≤ 2 * ((1 : ℕ) : ℝ) * 2 ^ (-((4 * W + 2 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
      _ = 2 ^ (1 : ℤ) * 2 ^ (-((4 * W + 2 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by norm_num
      _ = 2 ^ (1 + -((4 * W + 2 : ℕ) : ℤ) + ((W : ℤ) - 9)) := by
        rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
      _ ≤ 2 ^ (-58 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      _ = _ := by rw [zpow_neg, one_div]; rfl
  have w₂ : 2 * ((run (4 * W)).error : ℝ) * 2 ^ (-(run (4 * W)).scale) ≤ 1 / 2 ^ 65 := by
    rw [er, sc]
    calc _ = (2 : ℝ) ^ (1 : ℤ) * 2 ^ (-((4 * W + 2 : ℕ) : ℤ)) := by norm_num
      _ = 2 ^ (1 + -((4 * W + 2 : ℕ) : ℤ)) := by rw [zpow_add₀ (by norm_num)]
      _ ≤ 2 ^ (-65 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      _ = _ := by rw [zpow_neg, one_div]; rfl
  refine one_input (inRange := false) (by simp) ho (value := value) (bound := bound) (fun hb b => (kernel hb b).1) hd
    (ddv := ddv) (ddb := ddb) ddk exact_eq (fun s h j hj => ?_) (fun hb hz b j hj => ⟨_, step, rfl, ?_⟩)
    (fun _ _ => ⟨_, step, rfl, .inr ⟨hh, ne, w₁.trans (by rw [U_val]; norm_num)⟩⟩)
    (more := fun _ _ => False) (fun _ _ h => h.elim) (fun b s h => no_more (hf b s h)) b₁ b₂
  · rw [hs] at h
    simp only [steps, List.mem_map] at h
    obtain ⟨V, -, rfl⟩ := h
    refine o.settle_sound ?_ (core V).1 hj
    exact hq V
  · obtain ⟨⟨k₁, k₂, k₃, k₄⟩, k₅⟩ := kernel hb b
    dsimp only
    set w := 2 * ((run (4 * W)).error : ℝ) * 2 ^ (-(run (4 * W)).scale) with hw
    have y₁ := away hb hz
    rcases le_total (|c.y| * o.factor) (9 / 20) with small | big
    · exact decide_near_zero hh ne (w₁.trans (by norm_num)) (lt_of_le_of_lt w₂ (lt_of_lt_of_le (by norm_num) y₁)) small
    refine decide_of_fp' b (ho hb) k₁ k₂ k₃ hj hh ne ?_
    rw [← hw]
    have B₀ : 0 < bound b := lt_of_lt_of_le (by positivity) k₂
    refine le_of_mul_le_mul_right ?_ f₀
    have k₄' : |value b - c.y| * o.factor ≤ 1.2 * bound b * o.factor := by gcongr
    have k₅' : (|value b - c.y| + 0.075 * (U * |value b|)) * o.factor ≤ 5 / 4 * bound b * o.factor := by gcongr
    have tri : |c.y| * o.factor ≤ (|value b| + |value b - c.y|) * o.factor := by
      gcongr
      calc |c.y| = |value b - (value b - c.y)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [U_val] at k₅'
    norm_num at w₁
    rcases le_total (bound b * o.factor) (1 / 100) with c | c <;> linarith

end Libq
