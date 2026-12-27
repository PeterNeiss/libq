module

public import Libq.QuickTrig
public import Libq.QuickExp
public import Libq.Sqrt

/-!
# The quick pass of a multivector's exp

`quick_pass` (include/q/units/detail/geoalg_exp.hpp): e^a, sin λ and cos λ from the quick kernels, λ = √(Σ yⱼ²) as a
pair, whose low part shifts the kernels' results, and one or two products of pairs per part.
-/

@[expose] public section

namespace Libq
open Real

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `quick_times`. -/
def quickTimes (a c : DD α) : QuickParts α :=
  let p := b.twoProd a.hi c.hi
  ⟨p.hi, a.hi, c.lo, b.rnd (p.lo + b.prod 113 a.lo (b.rnd (c.hi + c.lo)))⟩
/-- `quick_times_tight`. -/
def quickTimesTight (t c : DD α) : QuickParts α :=
  let p := b.twoProd t.hi c.hi
  ⟨p.hi, t.hi, c.lo, b.rnd (p.lo + b.prod 114 t.lo c.hi)⟩
/-- `quick_ratio`. -/
def quickRatio (y : α) (i : DD α) : DD α :=
  let p := b.twoProd y i.hi
  ⟨p.hi, b.rnd (p.lo + b.prod 115 y i.lo)⟩
/-- `quick_shift`. -/
def quickShift (v : QuickParts α) (l slope : α) : QuickParts α := ⟨v.p, v.a, v.e, b.rnd (l * slope + v.r)⟩
/-- `quick_squares`: Σ yⱼ², the high parts summed exactly, the low ones in double. -/
def quickSquares (y : List α) : DD α :=
  let z := y.foldl (fun (z : DD α) y =>
    let p := b.twoProd y y
    let t := b.twoSum z.hi p.hi
    ⟨t.hi, b.rnd (z.lo + b.rnd (t.lo + p.lo))⟩) ⟨0, 0⟩
  b.fastTwoSum z.hi z.lo
/-- `sqrt_inv`: √z and 1/√z. -/
def sqrtInv (z : DD α) : DD α × DD α :=
  let y := b.root z.hi
  let i := b.rnd (1 / y)
  let e := b.rnd (b.rnd (-y * y + z.hi) + z.lo)
  let l := b.rnd (e * b.rnd (1 / 2 * i))
  let r := b.rnd (b.rnd (-y * i + 1) - b.prod 116 l i)
  (b.fastTwoSum y l, b.fastTwoSum i (b.rnd (r * i)))

/-- sin or cos of the pair `l`. -/
def gaQuickTrig (cosine : Bool) (l : DD α) : QuickParts α :=
  b.quickShift (b.quickTrigParts cosine l.hi) l.lo
    (if cosine then -(b.quickTrigParts false l.hi).p else (b.quickTrigParts true l.hi).p)
/-- `v` times e^a, where there is a scalar part `a`. -/
def gaQuickScale (a : Option α) (v : QuickParts α) : QuickParts α :=
  match a with
  | none => v
  | some a => b.quickTimes (b.quickExp a) (b.pairOf v)
/-- `quick_pass` for two blades or more, from λ and 1/λ: the scalar part, and the part of a blade of input `y`. -/
def gaQuickScalar (a : Option α) (l : DD α) : QuickParts α := b.gaQuickScale a (b.gaQuickTrig true l)
def gaQuickBlade (a : Option α) (l i : DD α) (y : α) : QuickParts α :=
  b.quickTimesTight (b.quickRatio y i) (b.pairOf (b.gaQuickScale a (b.gaQuickTrig false l)))

end Machine

/-! ## The products -/

/-- e^a times a sine or a cosine: `a` within `ε` of `X`, relatively to its high part `h`, and `c` within `e` of `y`. -/
theorem quickTimes_near (b : Build) {a c : DD ℝ} {X y e : ℝ} (a₀ : 0 < a.hi) (a₁ : IsDouble a.hi)
    (a₃ : |a.lo| ≤ 8.47e-5 * a.hi) (a₄ : |a.val - X| ≤ 6.5e-20 * a.hi + 30 * η) (c₁ : IsDouble c.hi)
    (c₃ : |c.lo| ≤ 7.62e-5) (c₄ : |c.val - y| ≤ e) (hy : |y| ≤ 1) (he : e ≤ 1e-14) :
    (b.quickTimes a c).Near (X * y) ((1.0001 * e + 1.24e-19) * a.hi + 80 * η) (1.62e-4 * a.hi + 10 * η)
      ∧ |(b.quickTimes a c).p| ≤ 1.0001 * a.hi + 10 * η := by
  have hU := U_val
  have hη := η_pos
  have e₀ : 0 ≤ e := (abs_nonneg _).trans c₄
  have cv : |c.val| ≤ 1.00001 := by tri
  have ch : |c.hi| ≤ 1.00009 := by
    have : c.hi = c.val - c.lo := by unfold DD.val; ring
    rw [this]; have := abs_sub c.val c.lo; linarith
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec a₁ c₁
  unfold Machine.quickTimes
  dsimp only
  set p := b.twoProd a.hi c.hi
  have ah : |a.hi| = a.hi := abs_of_pos a₀
  have m₁ : |a.hi * c.hi| ≤ 1.00009 * a.hi := by rw [abs_mul, ah]; nlinarith
  have m₂ : |a.hi * c.lo| ≤ 7.62e-5 * a.hi := by rw [abs_mul, ah]; nlinarith
  have w := b.rnd_err (c.hi + c.lo)
  change |_ - c.val| ≤ U * |c.val| + η at w
  set d := b.rnd (c.hi + c.lo)
  have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
  have w₁ : |d - c.val| ≤ 1.0001 * U := by rw [hU] at *; linarith
  have d₁ : |d| ≤ 1.0001 := by tri
  have m₃ : |a.lo * d| ≤ 8.471e-5 * a.hi := by
    refine (abs_mul_le a₃ d₁).trans ?_; linarith
  have m₄ : |a.lo * (d - c.val)| ≤ 8.471e-5 * U * a.hi := by
    refine (abs_mul_le a₃ w₁).trans ?_; rw [hU]; linarith
  have q := b.prod_err 113 a.lo d
  set s := b.prod 113 a.lo d
  have r₁ := b.rnd_err (p.lo + s)
  set r := b.rnd (p.lo + s)
  have m₅ : |(a.val - X) * c.val| ≤ 6.5001e-20 * a.hi + 31 * η := by
    refine (abs_mul_le a₄ cv).trans ?_; linarith
  have X₁ : |X| ≤ 1.0001 * a.hi + 30 * η := by
    have : |a.val| ≤ a.hi + 8.47e-5 * a.hi := by unfold DD.val; tri
    tri
  have m₆ : |X * (c.val - y)| ≤ 1.0001 * e * a.hi + 30 * η := by
    refine (abs_mul_le X₁ c₄).trans ?_
    have : 30 * η * e ≤ 30 * η * 1 := by gcongr; linarith
    linarith
  have rest : |a.hi * c.lo + r| ≤ 1.62e-4 * a.hi + 10 * η := by rw [hU] at *; tri
  refine ⟨⟨p₁, a₁, b.rnd_double _, ?_, rest, ?_⟩, ?_⟩
  · exact c₃.trans (by norm_num)
  · have split : p.hi + (a.hi * c.lo + r) - X * y = (p.val - a.hi * c.hi) + (r - (p.lo + s)) + (s - a.lo * d)
        + a.lo * (d - c.val) + (a.val - X) * c.val + X * (c.val - y) := by unfold DD.val; ring
    rw [split]
    rw [hU] at *
    tri
  · rw [hU] at *; tri

/-- yⱼ/λ times the pair `c`, next to `w` within `e` and `k·η`, both relatively to `h`: `t` is a ratio of at most 1, and
the low part of `c` at most `κ·h`. -/
theorem quickTimesTight_within (b : Build) {t c : DD ℝ} {q w e h k κ : ℝ} (h₀ : 0 < h) (t₁ : IsDouble t.hi)
    (t₃ : |t.lo| ≤ 3.1 * U) (t₄ : |t.val - q| ≤ 1 / 2 ^ 87) (hq : |q| ≤ 1) (c₁ : IsDouble c.hi)
    (c₃ : |c.lo| ≤ κ * h) (κ₀ : 0 ≤ κ) (κ₁ : κ ≤ 1.63e-4) (c₄ : |c.val - w| ≤ e * h + k * η) (hw : |w| ≤ 1.0002 * h)
    (k₁ : k ≤ 1000) (he : e ≤ 1e-14) (h₁ : h ≤ 2 ^ 110) :
    (b.quickTimesTight t c).Near (q * w) ((e + 4.15 * U * κ + 1e-26) * h + (k + 10) * η)
      ((1.001 * κ + 6 * U) * h + 10 * η) := by
  have hU := U_val
  have hη := η_pos
  have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
  have K₀ : 0 ≤ κ * h := by positivity
  have K₁ : κ * h ≤ 1.63e-4 * h := by gcongr
  have cv : |c.val| ≤ 1.00021 * h + k * η := by
    have : e * h ≤ 1e-14 * h := by gcongr
    tri
  have ch : |c.hi| ≤ 1.0004 * h + k * η := by
    have : c.hi = c.val - c.lo := by unfold DD.val; ring
    rw [this]; have := abs_sub c.val c.lo; linarith
  have tv : |t.hi| ≤ 1.0000001 := by
    have : t.hi = t.val - t.lo := by unfold DD.val; ring
    rw [this]; have := abs_sub t.val t.lo; rw [hU] at *; tri
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec t₁ c₁
  unfold Machine.quickTimesTight
  dsimp only
  set p := b.twoProd t.hi c.hi
  have kη : k * η ≤ 1000 * η := by gcongr
  have small : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B * h + k * η → 0 ≤ A → |x * y| ≤ A * B * h + A * (k * η) :=
    fun {x y A B} hx hy _ => (abs_mul_le hx hy).trans (le_of_eq (by ring))
  have m₁ := small tv ch (by norm_num)
  have m₂ : |t.hi * c.lo| ≤ 1.0000001 * (κ * h) := by refine (abs_mul_le tv c₃).trans ?_; linarith
  have m₃ := small t₃ ch (by positivity)
  have m₄ : |t.lo * c.lo| ≤ 3.1 * U * (κ * h) := abs_mul_le t₃ c₃
  have q₁ := b.prod_err 114 t.lo c.hi
  set s := b.prod 114 t.lo c.hi
  have r₁ := b.rnd_err (p.lo + s)
  set r := b.rnd (p.lo + s)
  have m₅ := small (x := t.val - q) t₄ cv (by positivity)
  have m₆ : |q * (c.val - w)| ≤ 1 * (e * h + k * η) := abs_mul_le hq c₄
  have rest : |t.hi * c.lo + r| ≤ (1.001 * κ + 6 * U) * h + 10 * η := by rw [hU] at *; tri
  refine ⟨p₁, t₁, b.rnd_double _, ?_, rest, ?_⟩
  · refine c₃.trans (K₁.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans (by norm_num)))
  · have split : p.hi + (t.hi * c.lo + r) - q * w = (p.val - t.hi * c.hi) + (r - (p.lo + s)) + (s - t.lo * c.hi)
        - t.lo * c.lo + (t.val - q) * c.val + q * (c.val - w) := by unfold DD.val; ring
    rw [split]
    rw [hU] at *
    tri

/-- With the low parts of e^a's product. -/
theorem quickTimesTight_near (b : Build) {t c : DD ℝ} {q w e h k : ℝ} (h₀ : 0 < h) (t₁ : IsDouble t.hi)
    (t₃ : |t.lo| ≤ 3.1 * U) (t₄ : |t.val - q| ≤ 1 / 2 ^ 87) (hq : |q| ≤ 1) (c₁ : IsDouble c.hi)
    (c₃ : |c.lo| ≤ 1.63e-4 * h) (c₄ : |c.val - w| ≤ e * h + k * η) (hw : |w| ≤ 1.0002 * h)
    (k₁ : k ≤ 1000) (he : e ≤ 1e-14) (h₁ : h ≤ 2 ^ 110) :
    (b.quickTimesTight t c).Near (q * w) ((e + 7.6e-20) * h + (k + 10) * η) (1.64e-4 * h + 10 * η) := by
  have n := quickTimesTight_within b h₀ t₁ t₃ t₄ hq c₁ c₃ (by norm_num) le_rfl c₄ hw k₁ he h₁
  have := U_val
  have e₁ : (e + 4.15 * U * 1.63e-4 + 1e-26) * h ≤ (e + 7.6e-20) * h := by gcongr ?_ * h; rw [this]; linarith
  have e₂ : (1.001 * 1.63e-4 + 6 * U) * h ≤ 1.64e-4 * h := by gcongr; rw [this]; norm_num
  exact ⟨n.p, n.a, n.r, n.e, n.rest.trans (by linarith), n.err.trans (by linarith)⟩

/-- The ratio y/λ, from λ's inverse. -/
theorem quickRatio_near (b : Build) {y l : ℝ} {i : DD ℝ} (hy : IsDouble y) (i₁ : i.Ok) (l₀ : 0 < l) (hl : |y| ≤ l)
    (i₂ : |i.val - 1 / l| ≤ 1 / 2 ^ 88 * (1 / l)) :
    IsDouble (b.quickRatio y i).hi ∧ |(b.quickRatio y i).lo| ≤ 3.1 * U
      ∧ |(b.quickRatio y i).val - y / l| ≤ 1 / 2 ^ 87 := by
  have hU := U_val
  have hη := η_pos
  have η₂ : η ≤ 1e-9 * (U * U) := by rw [hU]; have := η_tri; norm_num at this ⊢; linarith
  have li : 0 < 1 / l := by positivity
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hy i₁.hi
  unfold Machine.quickRatio
  dsimp only
  set p := b.twoProd y i.hi
  have unit : |y| * (1 / l) ≤ 1 := by rw [mul_one_div]; exact div_le_one_of_le₀ hl l₀.le
  have iv : |i.val| ≤ 1.00001 * (1 / l) := by
    have : |i.val| ≤ 1 / l + 1 / 2 ^ 88 * (1 / l) := by have := abs_of_pos li; tri
    linarith
  have times : ∀ {z k : ℝ}, 0 ≤ k → |z| ≤ k * (1 / l) → |y * z| ≤ k := fun {z k} k₀ hz => by
    rw [abs_mul]
    calc |y| * |z| ≤ |y| * (k * (1 / l)) := by gcongr
      _ = k * (|y| * (1 / l)) := by ring
      _ ≤ k * 1 := by gcongr
      _ = k := mul_one k
  have ih := i₁.hi_le
  have il := i₁.lo_le
  have m₁ : |y * i.hi| ≤ 1.0001 := times (by norm_num) (by rw [hU] at ih; linarith)
  have m₂ : |y * i.lo| ≤ 1.002 * U := times (by positivity) (by rw [hU] at *; linarith)
  have m₃ : |y * (i.val - 1 / l)| ≤ 1 / 2 ^ 88 := times (by positivity) i₂
  have q₁ := b.prod_err 115 y i.lo
  set s := b.prod 115 y i.lo
  have r₁ := b.rnd_err (p.lo + s)
  set r := b.rnd (p.lo + s)
  refine ⟨p₁, ?_, ?_⟩
  · rw [hU] at *; tri
  · have split : p.hi + r - y / l = (p.val - y * i.hi) + (r - (p.lo + s)) + (s - y * i.lo) + y * (i.val - 1 / l) := by
      unfold DD.val; ring
    change |p.hi + r - y / l| ≤ _
    rw [split]
    rw [hU] at *
    tri

/-! ## The root and its inverse -/

set_option maxHeartbeats 1000000 in
/-- λ = √z and 1/λ, of a positive z that is a pair. -/
theorem sqrtInv_near (b : Build) {z : DD ℝ} (o : z.Ok) (h₀ : 2 ^ (-600 : ℤ) ≤ z.hi) (h₁ : z.hi ≤ 2 ^ (600 : ℤ)) :
    (b.sqrtInv z).1.Ok ∧ (b.sqrtInv z).2.Ok ∧ 0 < √z.val
      ∧ |(b.sqrtInv z).1.val - √z.val| ≤ 7 * (U * U) * √z.val
      ∧ |(b.sqrtInv z).2.val - 1 / √z.val| ≤ 24 * (U * U) * (1 / √z.val) := by
  have hU := U_val
  have Z₀ : 0 < z.hi := lt_of_lt_of_le (by positivity) h₀
  have S₀ := sqrt_pos.2 Z₀
  have SS := mul_self_sqrt Z₀.le
  have l₀ := o.small
  rw [abs_of_pos Z₀] at l₀
  -- nothing here comes near the least doubles
  have tiny : ∀ {k : ℤ} {w : ℝ}, -900 ≤ k → 2 ^ k ≤ w → η ≤ 1e-9 * (U * U * w) := fun {k w} hk hw => by
    have c : (2 : ℝ) ^ (-137 : ℤ) ≤ 1e-9 * (U * U) := by rw [hU]; norm_num
    calc η ≤ 2 ^ (-137 : ℤ) * 2 ^ k := by
          unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ 1e-9 * (U * U) * w := by gcongr
      _ = _ := by ring
  have ηh := tiny (by norm_num) h₀
  have S₁ : (2 : ℝ) ^ (-300 : ℤ) ≤ √z.hi := by
    refine le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h₀)
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  have S₂ : √z.hi ≤ (2 : ℝ) ^ (300 : ℤ) := by
    refine (sqrt_le_sqrt h₁).trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ (600 : ℤ) = (2 ^ (300 : ℤ)) ^ 2 by rw [← zpow_natCast, ← zpow_mul]; norm_num]
    exact sqrt_sq (by positivity)
  have ηS := tiny (by norm_num) S₁
  have e₁ := root_err b z.hi
  have yd : IsDouble (b.root z.hi) := by rw [b.root_eq]; exact b.rnd_double _
  unfold Machine.sqrtInv
  dsimp only
  set S := √z.hi
  set y := b.root z.hi
  have y₁ : |y - S| ≤ 1.0001 * (U * S) := by rw [hU] at *; linarith
  have yb := abs_le.1 y₁
  have y₂ : 0.9999 * S ≤ y := by rw [hU] at yb; linarith [yb.1]
  have y₃ : y ≤ 1.0001 * S := by rw [hU] at yb; linarith [yb.2]
  have y₀ : 0 < y := by linarith
  -- 1/y, whose product with y is near 1
  have ηi : η ≤ 1e-9 * (U * U * (1 / y)) := by
    refine tiny (k := -301) (by norm_num) ?_
    rw [zpow_neg, ← one_div]
    refine one_div_le_one_div_of_le y₀ (y₃.trans ?_)
    have : (2 : ℝ) ^ (301 : ℤ) = 2 * 2 ^ (300 : ℤ) := by rw [← zpow_one_add₀ (by norm_num)]; norm_num
    rw [this]; gcongr; norm_num
  have i₁ := b.rnd_err (1 / y)
  set i := b.rnd (1 / y)
  have yi : y * (1 / y) = 1 := by field_simp
  have j₀ : 0 < 1 / y := by positivity
  rw [abs_of_pos j₀] at i₁
  have i₂ : |i - 1 / y| ≤ 1.0001 * U * (1 / y) := by rw [hU] at *; linarith
  have i₃ : |y * i - 1| ≤ 1.0001 * U := by
    have e : y * i - 1 = y * (i - 1 / y) := by rw [mul_sub, yi]
    rw [e, abs_mul, abs_of_pos y₀]
    calc _ ≤ y * (1.0001 * U * (1 / y)) := by gcongr
      _ = 1.0001 * U * (y * (1 / y)) := by ring
      _ = _ := by rw [yi, mul_one]
  have ib := abs_le.1 i₂
  have i₀ : 0 < i := by rw [hU] at ib; linarith [ib.1]
  have i₄ : i * S ≤ 1.0003 := by
    have : i * (0.9999 * S) ≤ i * y := by gcongr
    have := (abs_le.1 i₃).2
    rw [hU] at this; linarith
  have hd := b.rnd_mul_zpow (b.rnd_double (1 / y)) (-1)
  rw [show b.rnd (1 / y) * 2 ^ (-1 : ℤ) = 1 / 2 * i by rw [zpow_neg_one]; ring] at hd
  set d := b.rnd (1 / 2 * i)
  -- the residual and λ's low part
  have Uh : 0 < U * z.hi := by positivity
  have r₁ : |-y * y + z.hi| ≤ 2.001 * (U * z.hi) := by
    have : -y * y + z.hi = -(y - S) * (y + S) := by rw [← SS]; ring
    rw [this, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < y + S)]
    calc _ ≤ 1.0001 * (U * S) * (2.0001 * S) := by gcongr; linarith
      _ = 2.00030001 * (U * (S * S)) := by ring
      _ ≤ _ := by rw [SS]; linarith
  have e₂ := b.rnd_err (-y * y + z.hi)
  set r := b.rnd (-y * y + z.hi)
  have e₃ := b.rnd_err (r + z.lo)
  set n := b.rnd (r + z.lo)
  have res : |z.hi + z.lo - y * y| ≤ 3.0011 * (U * z.hi) := by tri
  have n₁ : |n - (z.hi + z.lo - y * y)| ≤ 5.01 * (U * U * z.hi) := by rw [hU] at *; tri
  have n₂ : |n| ≤ 3.0012 * (U * z.hi) := by rw [hU] at *; tri
  have over : ∀ {k w : ℝ}, 0 ≤ k → |w| ≤ k * z.hi → |w * (1 / y)| ≤ 1.0002 * (k * S) := fun {k w} hk hw => by
    rw [mul_one_div, abs_div, abs_of_pos y₀, div_le_iff₀ y₀]
    calc |w| ≤ k * (S * S) := by rw [SS]; exact hw
      _ = k * S * S := by ring
      _ ≤ k * S * (1.00011 * y) := by gcongr; linarith
      _ ≤ _ := by
        have : 0 ≤ k * S * y := by positivity
        linarith
  have o₁ := over (k := 5.01 * (U * U)) (by positivity) (by rw [mul_assoc]; exact n₁)
  have o₂ := over (k := 3.0012 * U) (by positivity) (by rw [mul_assoc]; exact n₂)
  have e₄ := b.rnd_err (n * d)
  set l := b.rnd (n * d)
  have jy : 1 / y ≤ 1.0002 * (1 / S) := by
    rw [mul_one_div, div_le_div_iff₀ y₀ S₀]; linarith
  have g₁ : |n * (i - 1 / y)| ≤ 1.0001 * U * (3.0019 * U * S) := by
    rw [abs_mul]
    calc |n| * |i - 1 / y| ≤ |n| * (1.0001 * U * (1 / y)) := by gcongr
      _ = 1.0001 * U * |n * (1 / y)| := by rw [abs_mul, abs_of_pos j₀]; ring
      _ ≤ _ := by gcongr; linarith
  have g₂ : |n * (d - 1 / 2 * i)| ≤ 1e-9 * (U * U * S) := by
    have big : |n| ≤ 2 ^ (601 : ℤ) := by
      have : (2 : ℝ) ^ (601 : ℤ) = 2 * 2 ^ (600 : ℤ) := by rw [← zpow_one_add₀ (by norm_num)]; norm_num
      have q : |n| ≤ 2 * z.hi := by rw [hU] at n₂; linarith
      rw [this]; exact q.trans (by gcongr)
    have t : (2 : ℝ) ^ (601 : ℤ) * η ≤ 1e-9 * (U * U * 2 ^ (-300 : ℤ)) := by
      have c : (2 : ℝ) ^ (-137 : ℤ) ≤ 1e-9 * (U * U) := by rw [hU]; norm_num
      calc (2 : ℝ) ^ (601 : ℤ) * η = 2 ^ (-174 : ℤ) * 2 ^ (-300 : ℤ) := by
            unfold η; rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ 2 ^ (-137 : ℤ) * 2 ^ (-300 : ℤ) := by gcongr <;> norm_num
        _ ≤ 1e-9 * (U * U) * 2 ^ (-300 : ℤ) := by gcongr
        _ = _ := by ring
    refine (abs_mul_le big hd).trans (t.trans ?_)
    gcongr
  have l₁ : |l - (z.hi + z.lo - y * y) * (1 / y) / 2| ≤ 5.52 * (U * U * S) := by
    have e : l - (z.hi + z.lo - y * y) * (1 / y) / 2 = (l - n * d) + n * (d - 1 / 2 * i) + n * (i - 1 / y) / 2
      + (n - (z.hi + z.lo - y * y)) * (1 / y) / 2 := by ring
    have nd : n * d = n * (d - 1 / 2 * i) + n * (i - 1 / y) / 2 + n * (1 / y) / 2 := by ring
    have h2 : ∀ x : ℝ, |x / 2| = |x| / 2 := fun x => by rw [abs_div, abs_two]
    have nd' : |n * d| ≤ 1.502 * (U * S) := by
      rw [nd]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [h2, h2]; rw [hU] at *; linarith
    rw [e]
    refine (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [h2, h2]; rw [hU] at *; linarith
  have h2 : ∀ x : ℝ, |x / 2| = |x| / 2 := fun x => by rw [abs_div, abs_two]
  have l₂ : |l| ≤ 1.502 * (U * S) := by
    have o₃ := over (k := 3.0011 * U) (by positivity) (by rw [mul_assoc]; exact res)
    have h := h2 ((z.hi + z.lo - y * y) * (1 / y))
    rw [hU] at *; tri
  -- Newton's step from y: what is left is the square of its error
  have t₀ : 0 < z.val := by unfold DD.val; rw [hU] at l₀; tri
  have T₀ := sqrt_pos.2 t₀
  have TT := mul_self_sqrt t₀.le
  set T := √z.val
  have T₁ : 0.9999 * S ≤ T := by
    refine le_sqrt_of_sq_le ?_
    have := (abs_le.1 l₀).1
    change _ ≤ z.hi + z.lo
    rw [mul_pow, sq S, SS]; rw [hU] at this; linarith
  have Te : (T - y) * (T + y) = z.hi + z.lo - y * y := by
    have : z.hi + z.lo = T * T := TT.symm
    rw [this]; ring
  have Tn : |T - y| ≤ 1.503 * (U * S) := by
    have p : |T - y| * (T + y) ≤ 3.0011 * (U * z.hi) := by
      rw [← abs_of_pos (by linarith : 0 < T + y), ← abs_mul, Te]; exact res
    have q : |T - y| * (1.9998 * S) ≤ 3.0011 * U * S * S := by
      calc _ ≤ |T - y| * (T + y) := by gcongr; linarith
        _ ≤ _ := p.trans (le_of_eq (by rw [← SS]; ring))
    have q' : |T - y| * 1.9998 * S ≤ 3.0011 * U * S * S := by linarith
    have := le_of_mul_le_mul_right q' S₀
    linarith
  have newton : |y + (z.hi + z.lo - y * y) * (1 / y) / 2 - T| ≤ 1.131 * (U * U * S) := by
    have e : y + (z.hi + z.lo - y * y) * (1 / y) / 2 - T = (T - y) ^ 2 * (1 / y) / 2 := by
      rw [← Te]; field_simp; ring
    have q : (T - y) ^ 2 ≤ 2.2591 * (U * U) * z.hi := by
      rw [← sq_abs, ← SS]
      calc |T - y| ^ 2 ≤ (1.503 * (U * S)) ^ 2 := by gcongr
        _ = 2.259009 * (U * U * (S * S)) := by ring
        _ ≤ _ := by
          have : 0 ≤ U * U * (S * S) := by positivity
          linarith
    have q₂ := over (k := 2.2591 * (U * U)) (by positivity) (by rwa [abs_of_nonneg (sq_nonneg _)])
    rw [e, h2]
    have : 0 ≤ U * U * S := by positivity
    linarith
  have total : |y + l - T| ≤ 6.7 * (U * U * S) := by
    have : 0 ≤ U * U * S := by positivity
    exact (abs_of_add (y + (z.hi + z.lo - y * y) * (1 / y) / 2 - T) (l - (z.hi + z.lo - y * y) * (1 / y) / 2)
      (by ring)).trans (by linarith)
  have total' : |y + l - T| ≤ 7 * (U * U) * T := by
    have q : U * U * (0.9999 * S) ≤ U * U * T := by gcongr
    have : 0 ≤ U * U * S := by positivity
    linarith
  obtain ⟨k₁, k₂, -⟩ := b.fastTwoSum_spec yd (b.rnd_double _ : IsDouble l) (Build.leads_of (by
    rw [abs_of_pos y₀]; have := Build.slack_pos; rw [hU] at l₂; linarith))
  -- the inverse: i·(1 + ρ) with ρ = 1 − (y + l)·i
  have li : |l * i| ≤ 1.5025 * U := by
    rw [abs_mul, abs_of_pos i₀]
    calc |l| * i ≤ 1.502 * (U * S) * i := by gcongr
      _ = 1.502 * U * (i * S) := by ring
      _ ≤ 1.502 * U * 1.0003 := by gcongr
      _ ≤ _ := by linarith [U_pos]
  have η₂ : η ≤ 1e-9 * (U * U) := by rw [hU]; have := η_tri; norm_num at this ⊢; linarith
  have s₁ := b.rnd_err (-y * i + 1)
  rw [show -y * i + 1 = -(y * i - 1) by ring] at s₁ ⊢
  set u := b.rnd (-(y * i - 1))
  have s₂ := b.prod_err 116 l i
  set v := b.prod 116 l i
  have s₃ := b.rnd_err (u - v)
  set ρ := b.rnd (u - v)
  have ρ₁ : |ρ - (1 - (y + l) * i)| ≤ 5.1 * (U * U) := by
    rw [show 1 - (y + l) * i = -(y * i - 1) - l * i by ring]; rw [hU] at *; tri
  have ρ₂ : |1 - (y + l) * i| ≤ 2.503 * U := by
    rw [show 1 - (y + l) * i = -(y * i - 1) - l * i by ring]; tri
  have ρ₃ : |ρ| ≤ 2.504 * U := by rw [hU] at *; tri
  have s₄ := b.rnd_err (ρ * i)
  set k := b.rnd (ρ * i)
  have ρi : |ρ * i| ≤ 2.504 * U * i := by rw [abs_mul, abs_of_pos i₀]; gcongr
  have i₅ : 1 / y ≤ 1.0002 * i := by rw [hU] at ib; linarith [ib.1]
  have k₃ : |k| ≤ 2.505 * U * i := by rw [hU] at *; tri
  have dk : IsDouble k := b.rnd_double _
  obtain ⟨m₁, m₂, -⟩ := b.fastTwoSum_spec (b.rnd_double _ : IsDouble i) dk (Build.leads_of (by
    rw [abs_of_pos i₀]; have := Build.slack_pos; rw [hU] at k₃; linarith))
  refine ⟨k₁, m₁, T₀, by rw [k₂]; exact total', ?_⟩
  rw [m₂]
  -- times λ: (i + k)·λ − 1
  have iT : |i * T| ≤ 1.0005 := by
    rw [abs_of_pos (by positivity)]
    have : T ≤ 1.0001 * S := by have := (abs_le.1 total).1; have := (abs_le.1 l₂).2; rw [hU] at *; linarith
    calc i * T ≤ i * (1.0001 * S) := by gcongr
      _ = 1.0001 * (i * S) := by ring
      _ ≤ _ := by linarith
  have times : ∀ {w c : ℝ}, |w| ≤ c * i → 0 ≤ c → |w * T| ≤ 1.0005 * c := fun {w c} hw hc => by
    rw [abs_mul, abs_of_pos T₀]
    calc |w| * T ≤ c * i * T := by gcongr
      _ = c * (i * T) := by ring
      _ ≤ c * 1.0005 := by gcongr; exact (le_abs_self _).trans iT
      _ = _ := by ring
  have c₁ := times (w := k - ρ * i) (c := 2.505 * (U * U)) (by rw [hU] at *; linarith) (by positivity)
  have c₂ : |i * (y + l - T)| ≤ 7.004 * (U * U) := by
    rw [abs_mul, abs_of_pos i₀]
    calc i * |y + l - T| ≤ i * (6.7 * (U * U * S)) := by gcongr
      _ = 6.7 * (U * U) * (i * S) := by ring
      _ ≤ 6.7 * (U * U) * 1.0003 := by gcongr
      _ ≤ _ := by linarith [mul_self_nonneg U]
  have c₃ := abs_mul_le ρ₂ ρ₂
  have c₄ := abs_mul_le ρ₁ iT
  have c₅ := abs_mul_le ρ₂ c₂
  have whole : |(i + k) * T - 1| ≤ 24 * (U * U) := by
    have e : (i + k) * T - 1 = (k - ρ * i) * T + (ρ - (1 - (y + l) * i)) * (i * T)
      - (1 - (y + l) * i) * (1 - (y + l) * i) - (1 - (y + l) * i) * (i * (y + l - T)) - i * (y + l - T) := by ring
    rw [e]; rw [hU] at *; tri
  have e : i + k - 1 / T = ((i + k) * T - 1) * (1 / T) := by field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / T)]
  gcongr

/-! ## The sum of the squares -/

/-- `s` = Σ yⱼ² of `n` terms, against the running pair. -/
structure SquareSum (z : DD ℝ) (s : ℝ) (n : ℕ) : Prop where
  hi : IsDouble z.hi
  lo : IsDouble z.lo
  small : |z.lo| ≤ 3 * n * (U * s) + 5 * n * η
  err : |z.val - s| ≤ 5 * n ^ 2 * (U * U * s) + 9 * n ^ 2 * η

theorem squareSum_step (b : Build) {z : DD ℝ} {s y : ℝ} {n : ℕ} (h : SquareSum z s n) (s₀ : 0 ≤ s) (hy : IsDouble y)
    (hn : n ≤ 100) :
    SquareSum (let p := b.twoProd y y
      let t := b.twoSum z.hi p.hi
      ⟨t.hi, b.rnd (z.lo + b.rnd (t.lo + p.lo))⟩) (s + y * y) (n + 1) := by
  have hU := U_val
  have hη := η_pos
  have y₀ : 0 ≤ y * y := mul_self_nonneg y
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hy hy
  rw [abs_of_nonneg y₀] at p₄ p₅
  dsimp only
  set p := b.twoProd y y
  obtain ⟨t₁, t₂, t₃⟩ := b.twoSum_spec h.hi p₁
  set t := b.twoSum z.hi p.hi
  have n₀ : (0 : ℝ) ≤ n := by positivity
  have n₁ : (n : ℝ) ≤ 100 := by exact_mod_cast hn
  have a₁ := h.small
  have a₂ := h.err
  set S := s + y * y with hS
  have S₀ : 0 ≤ S := by positivity
  have sS : s ≤ S := by linarith
  have yS : y * y ≤ S := by linarith
  -- everything in S, N·S, N²·S and the same of η
  have N₁ : (0 : ℝ) ≤ n * S := by positivity
  have N₂ : (0 : ℝ) ≤ n ^ 2 * S := by positivity
  have N₃ : (n : ℝ) * S ≤ 100 * S := by gcongr
  have N₄ : (n : ℝ) ^ 2 * S ≤ 100 * (n * S) := by rw [sq, mul_assoc]; gcongr
  have E₁ : (0 : ℝ) ≤ n * η := by positivity
  have E₂ : (0 : ℝ) ≤ n ^ 2 * η := by positivity
  have E₃ : (n : ℝ) * η ≤ 100 * η := by gcongr
  have E₄ : (n : ℝ) ^ 2 * η ≤ 100 * (n * η) := by rw [sq, mul_assoc]; gcongr
  have b₁ : |z.lo| ≤ 3 * (U * (n * S)) + 5 * (n * η) := by
    refine a₁.trans ?_
    have : 3 * (n : ℝ) * (U * s) ≤ 3 * n * (U * S) := by have := U_pos; gcongr
    linarith
  have b₂ : |z.val - s| ≤ 5 * (U * U * (n ^ 2 * S)) + 9 * (n ^ 2 * η) := by
    refine a₂.trans ?_
    have : 5 * (n : ℝ) ^ 2 * (U * U * s) ≤ 5 * n ^ 2 * (U * U * S) := by gcongr
    linarith
  have sum : |z.hi + p.hi| ≤ 1.0001 * S + 2 * (n * η) + 1000 * (n * η) + 2 * η := by
    have e : z.hi + p.hi = S + (z.val - s) - z.lo + (p.hi - y * y) := by rw [hS]; unfold DD.val; ring
    have := abs_of_nonneg S₀
    rw [e]; rw [hU] at *; tri
  have c₁ := t₁.lo_le
  rw [t₂] at c₁
  have r₁ := b.rnd_err (t.lo + p.lo)
  set w := b.rnd (t.lo + p.lo)
  have w₁ : |w| ≤ 2.002 * (U * S) + 3.01 * η := by rw [hU] at *; tri
  have r₂ := b.rnd_err (z.lo + w)
  set v := b.rnd (z.lo + w)
  have cast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  refine ⟨t₁.hi, b.rnd_double _, ?_, ?_⟩
  · change |v| ≤ _
    rw [cast]; rw [hU] at *; tri
  · have e : t.hi + v - S = (z.val - s) + (p.val - y * y) + (w - (t.lo + p.lo)) + (v - (z.lo + w)) := by
      have : t.hi = z.hi + p.hi - t.lo := by rw [← t₂]; unfold DD.val; ring
      rw [this, hS]; unfold DD.val; ring
    have r₁' : |w - (t.lo + p.lo)| ≤ 2.003 * (U * U * S) + 1.1 * η := by rw [hU] at *; tri
    have r₂' : |v - (z.lo + w)| ≤ U * (3 * (U * (n * S)) + 2.003 * (U * S)) + 1.1 * η := by rw [hU] at *; tri
    change |t.hi + v - S| ≤ _
    rw [e, cast]; rw [hU] at *; tri

theorem squares_fold (b : Build) {n : ℕ} (y : List ℝ) (hy : ∀ x ∈ y, IsDouble x) {z : DD ℝ} {s : ℝ}
    (h : SquareSum z s n) (s₀ : 0 ≤ s) (hn : n + y.length ≤ 100) :
    SquareSum (y.foldl (fun (z : DD ℝ) y =>
      let p := b.twoProd y y
      let t := b.twoSum z.hi p.hi
      ⟨t.hi, b.rnd (z.lo + b.rnd (t.lo + p.lo))⟩) z) (s + (y.map fun x => x * x).sum) (n + y.length) := by
  induction y generalizing z s n with
  | nil => simpa using h
  | cons x y ih =>
    simp only [List.length_cons, List.foldl_cons, List.map_cons, List.sum_cons] at hn ⊢
    have st := squareSum_step b h s₀ (hy x (by simp)) (by omega)
    have := ih (fun a ha => hy a (by simp [ha])) st (add_nonneg s₀ (mul_self_nonneg x)) (by omega)
    convert this using 1
    · ring
    · omega

/-- **The sum of the squares**, of at most 100 doubles that are not all below 2^-300. -/
theorem quickSquares_near (b : Build) {y : List ℝ} (hy : ∀ x ∈ y, IsDouble x) (hn : y.length ≤ 100)
    (h₀ : 2 ^ (-600 : ℤ) ≤ (y.map fun x => x * x).sum) :
    (b.quickSquares y).Ok
      ∧ |(b.quickSquares y).val - (y.map fun x => x * x).sum| ≤ 1 / 2 ^ 90 * (y.map fun x => x * x).sum
      ∧ (y.map fun x => x * x).sum ≤ 1.0001 * (b.quickSquares y).hi := by
  have hU := U_val
  have hη := η_pos
  have h := squares_fold b y hy (z := ⟨0, 0⟩) (s := 0) (n := 0)
    ⟨isDouble_zero, isDouble_zero, by simp, by simp [DD.val]⟩ le_rfl (by omega)
  rw [zero_add, zero_add] at h
  unfold Machine.quickSquares
  dsimp only
  set z := List.foldl _ _ y
  set s := (y.map fun x => x * x).sum
  have s₀ : 0 < s := lt_of_lt_of_le (by positivity) h₀
  have ηs : η ≤ 1e-60 * s := by
    calc η ≤ 2 ^ (-200 : ℤ) * 2 ^ (-600 : ℤ) := by
          unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 1e-60 * s := by gcongr; norm_num
  have n₁ : ((y.length : ℕ) : ℝ) ≤ 100 := by exact_mod_cast hn
  have a₁ : |z.lo| ≤ 301 * (U * s) := by
    have q : 3 * ((y.length : ℕ) : ℝ) * (U * s) + 5 * (y.length : ℕ) * η ≤ 3 * 100 * (U * s) + 5 * 100 * η := by
      have := U_pos; gcongr
    have := h.small
    rw [hU] at *; linarith
  have a₂ : |z.val - s| ≤ 50001 * (U * U * s) := by
    have q : 5 * ((y.length : ℕ) : ℝ) ^ 2 * (U * U * s) + 9 * (y.length : ℕ) ^ 2 * η
        ≤ 5 * 100 ^ 2 * (U * U * s) + 9 * 100 ^ 2 * η := by gcongr
    have := h.err
    rw [hU] at *; linarith
  have hi : |z.hi - s| ≤ 1e-10 * s := by
    rw [show z.hi - s = (z.val - s) - z.lo by unfold DD.val; ring]; rw [hU] at *; tri
  have zh : 0.9999 * s ≤ z.hi := by linarith [(abs_le.1 hi).1]
  obtain ⟨o₁, o₂, o₃⟩ := b.fastTwoSum_spec h.hi h.lo (Build.leads_of (by
    rw [abs_of_pos (by linarith : 0 < z.hi)]; have := Build.slack_pos; rw [hU] at a₁; linarith))
  refine ⟨o₁, ?_, ?_⟩
  · rw [o₂]
    refine a₂.trans ?_
    rw [hU]; norm_num; linarith
  · have := o₁.val_le
    have v : |(b.fastTwoSum z.hi z.lo).val - s| ≤ 1e-20 * s := by rw [o₂]; exact a₂.trans (by rw [hU]; linarith)
    have up : 0 ≤ (b.fastTwoSum z.hi z.lo).hi := by
      rw [o₃]; exact b.rnd_nonneg (by rw [hU] at a₁; linarith [(abs_le.1 a₁).1])
    rw [abs_of_nonneg up] at this
    rw [hU] at this; linarith [(abs_le.1 v).1, le_abs_self (b.fastTwoSum z.hi z.lo).val]

/-! ## The sine and cosine of a pair -/

theorem sin_shift {θ δ : ℝ} (hδ : |δ| ≤ 1) : |sin (θ + δ) - sin θ - δ * cos θ| ≤ δ ^ 2 := by
  have c₁ := one_sub_sq_div_two_le_cos (x := δ)
  have c₂ := cos_le_one δ
  have s₁ : |sin δ - δ| ≤ δ ^ 2 / 4 := by
    have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |sin x - x| ≤ x ^ 2 / 4 := fun x h₀ h₁ => by
      rcases h₀.eq_or_lt with rfl | h
      · simp
      · have a := sin_lt h
        have c := sin_gt_sub_cube h
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    rcases le_total 0 δ with h | h
    · exact key δ h ((le_abs_self _).trans hδ)
    · have := key (-δ) (by linarith) ((neg_le_abs δ).trans hδ)
      rw [sin_neg, show -sin δ - -δ = -(sin δ - δ) by ring, abs_neg, neg_sq] at this
      exact this
  have e : sin (θ + δ) - sin θ - δ * cos θ = sin θ * (cos δ - 1) + cos θ * (sin δ - δ) := by rw [sin_add]; ring
  have c₃ : |cos δ - 1| ≤ δ ^ 2 / 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg δ]
  have m₁ := abs_mul_le (abs_sin_le_one θ) c₃
  have m₂ := abs_mul_le (abs_cos_le_one θ) s₁
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith [sq_nonneg δ]

/-- The kernel's parts at λ's high part, with their rest shifted by its low part: against sin of λ + c·π/2,
for |λ| ≤ M. -/
theorem quickShift_near (b : Build) (cosine : Bool) {l : DD ℝ} {t s M : ℝ} (o : l.Ok) (h₀ : |t| ≤ M)
    (h₁ : |l.val - t| ≤ 1 / 2 ^ 88 * |t|) (M₁ : 1 ≤ M) (M₂ : M ≤ 1025)
    (hs : |s - cos (l.hi + (if cosine then 1 else 0) * (π / 2))| ≤ 7.62e-5) :
    let v := b.quickShift (b.quickTrigParts cosine l.hi) l.lo s
    v.Near (sin (t + (if cosine then 1 else 0) * (π / 2))) (7.8e-20 + 1.2e-20 * M) 7.61e-5
      ∧ |(b.pairOf v).lo| ≤ 7.62e-5 := by
  intro v
  have hU := U_val
  have hη := η_pos
  have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
  set q : ℝ := (if cosine then 1 else 0) * (π / 2)
  have lv : |l.val| ≤ 1.00001 * M := by tri
  have lh : |l.hi| ≤ 1.0001 * M := by have := o.hi_le; rw [hU] at this; linarith
  have hx' : |l.hi| ≤ 2 ^ 20 := by linarith
  have ll : |l.lo| ≤ 1.002 * U * M := by have := o.lo_le; rw [hU] at *; linarith
  obtain ⟨k₁, -, -, k₄⟩ := quickTrig_err b cosine o.hi hx'
  obtain ⟨r₁, r₂, r₃, r₄⟩ := quickRest_err b o.hi hx'
  have m : max 1 |l.hi| ≤ 1.0001 * M := max_le (by linarith) lh
  have m₁ := le_max_left 1 |l.hi|
  have r₅ : |(b.quickRest l.hi).lo| ≤ 1e-10 := by tri
  obtain ⟨t₁, t₂, t₃⟩ := trigTable_near b cosine (b.quickSteps l.hi)
  obtain ⟨-, p₂⟩ := quickSin_err b r₂ r₅
  obtain ⟨-, q₂⟩ := quickCos_err b r₂ r₅
  obtain ⟨-, -, -, -, o₅, o₆⟩ :=
    quickRotate_all b t₁ t₂ (abs_sin_le_one _) (abs_cos_le_one _) (t₃.imp (·.1) id) r₁ r₂ p₂ q₂
  set w := b.quickTrigParts cosine l.hi
  change |w.r| ≤ _ at o₅
  change |w.a| ≤ _ at o₆
  change |w.e| ≤ _ at q₂
  have pair : (b.quickTrig cosine l.hi).val = w.p + b.rnd (w.a * w.e + w.r) := rfl
  rw [pair] at k₄
  have ae := abs_mul_le o₆ q₂
  have g₁ := b.rnd_err (w.a * w.e + w.r)
  have c₀ := abs_cos_le_one (l.hi + q)
  have s₀ : |s| ≤ 1.0001 := by tri
  have g₂ := b.rnd_err (l.lo * s + w.r)
  have ls : |l.lo * s| ≤ 1.0022 * U * M := (abs_mul_le ll s₀).trans (by rw [hU]; linarith)
  have ld := abs_mul_le ll hs
  -- the shift itself
  have δ₁ : |t - l.hi - l.lo| ≤ 1 / 2 ^ 88 * M := by
    rw [show t - l.hi - l.lo = -(l.val - t) by unfold DD.val; ring, abs_neg]
    exact h₁.trans (by gcongr)
  have δ₂ : |t - l.hi| ≤ 1.003 * U * M := by rw [hU] at *; tri
  have δ₃ : |t - l.hi| ≤ 1 := by rw [hU] at *; linarith
  have near := sin_shift (θ := l.hi + q) δ₃
  rw [show l.hi + q + (t - l.hi) = t + q by ring, ← sq_abs] at near
  have δ₄ : |t - l.hi| ^ 2 ≤ (1.003 * U * M) * (1.003 * U * 1025) := by
    rw [sq]; gcongr; exact δ₂.trans (by gcongr)
  have δ₅ := abs_mul_le δ₁ c₀
  have rest : |v.a * v.e + v.r| ≤ 7.61e-5 := by
    change |w.a * w.e + b.rnd (l.lo * s + w.r)| ≤ _
    rw [hU] at *; tri
  have r' : |v.r| ≤ 3.2e-7 := by
    change |b.rnd (l.lo * s + w.r)| ≤ _
    rw [hU] at *; tri
  refine ⟨⟨k₁, t₁.ok.hi, b.rnd_double _, by change |w.e| ≤ _; exact q₂.trans (by norm_num), rest, ?_⟩, ?_⟩
  · have e : v.p + (v.a * v.e + v.r) - sin (t + q)
      = (w.p + b.rnd (w.a * w.e + w.r) - sin (l.hi + q)) - (b.rnd (w.a * w.e + w.r) - (w.a * w.e + w.r))
        + (b.rnd (l.lo * s + w.r) - (l.lo * s + w.r)) + l.lo * (s - cos (l.hi + q))
        - (t - l.hi - l.lo) * cos (l.hi + q) - (sin (t + q) - sin (l.hi + q) - (t - l.hi) * cos (l.hi + q)) := by
      change w.p + (w.a * w.e + b.rnd (l.lo * s + w.r)) - _ = _; ring
    rw [e]
    rw [hU] at *
    tri
  · have := b.rnd_err (v.a * v.e + v.r)
    change |b.rnd (v.a * v.e + v.r)| ≤ _
    rw [hU] at *; tri


/-! ## The parts -/

/-- The slopes: the other kernel's high part. -/
theorem quickSlope_near (b : Build) (cosine : Bool) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 1100) :
    |(if cosine then -(b.quickTrigParts false x).p else (b.quickTrigParts true x).p)
      - cos (x + (if cosine then 1 else 0) * (π / 2))| ≤ 7.62e-5 := by
  have key : ∀ c, |(b.quickTrigParts c x).p - sin (x + (if c then 1 else 0) * (π / 2))| ≤ 7.62e-5 := fun c => by
    obtain ⟨-, -, h₁, h₂⟩ := quickTrig_err b c hx (hx'.trans (by norm_num))
    have m : max 1 |x| ≤ 1100 := max_le (by norm_num) hx'
    change |(b.quickTrigParts c x).p - _| ≤ _
    have e : (b.quickTrig c x).val = (b.quickTrigParts c x).p + (b.quickTrig c x).lo := rfl
    rw [e] at h₂
    tri
  cases cosine
  · have := key true
    rw [ite_eq_left rfl, one_mul, sin_add_pi_div_two] at this
    simpa using this
  · have := key false
    rw [ite_eq_right (by decide), zero_mul, add_zero] at this
    have neg : ∀ p q : ℝ, -p - -q = -(p - q) := by intros; ring
    rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, cos_add_pi_div_two, neg, abs_neg]
    exact this

/-- sin and cos at a pair next to `t` ≤ M. -/
theorem gaQuickTrig_near (b : Build) (cosine : Bool) {l : DD ℝ} {t M : ℝ} (o : l.Ok) (h₀ : |t| ≤ M)
    (h₁ : |l.val - t| ≤ 1 / 2 ^ 88 * |t|) (M₁ : 1 ≤ M) (M₂ : M ≤ 1025) :
    (b.gaQuickTrig cosine l).Near (sin (t + (if cosine then 1 else 0) * (π / 2))) (7.8e-20 + 1.2e-20 * M) 7.61e-5
      ∧ |(b.pairOf (b.gaQuickTrig cosine l)).lo| ≤ 7.62e-5 := by
  refine quickShift_near b cosine o h₀ h₁ M₁ M₂ (quickSlope_near b cosine o.hi ?_)
  have := o.hi_le
  have := U_val
  rw [this] at *; tri

/-- Times e^a, for a sine or cosine whose parts are within `e`. -/
theorem gaQuickScale_near (b : Build) {a : ℝ} (ha : IsDouble a) (ha' : |a| ≤ 700) {v : QuickParts ℝ} {y e : ℝ}
    (hv : v.Near y e 7.61e-5) (lo : |(b.pairOf v).lo| ≤ 7.62e-5) (hy : |y| ≤ 1) (he : e ≤ 1e-15) :
    (b.gaQuickScale (some a) v).Near (exp a * y) ((1.0001 * e + 1.241e-19) * (b.quickExp a).hi + 80 * η)
        (1.62e-4 * (b.quickExp a).hi + 10 * η)
      ∧ 2 ^ (-1015 : ℤ) ≤ (b.quickExp a).hi ∧ exp a ≤ 1.0001 * (b.quickExp a).hi := by
  have hη := η_pos
  have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
  obtain ⟨k₁, -, k₃, k₄, k₅, -⟩ := quickExp_all b ha ha'
  have h₀ : 0 < (b.quickExp a).hi := lt_of_lt_of_le (by positivity) k₃
  have ηh : η ≤ 1e-9 * (b.quickExp a).hi := by
    calc η ≤ 1e-9 * 2 ^ (-1015 : ℤ) := by
          rw [show η = 2 ^ (-60 : ℤ) * 2 ^ (-1015 : ℤ) by unfold η; rw [← zpow_add₀ (by norm_num)]; norm_num]
          gcongr; norm_num
      _ ≤ _ := by gcongr
  obtain ⟨n, -⟩ := quickTimes_near b h₀ k₁ k₄ k₅ hv.p lo (e := e + η) (hv.pair b) hy (by linarith)
  refine ⟨⟨n.p, n.a, n.r, n.e, n.rest, n.err.trans ?_⟩, k₃, ?_⟩
  · have : 1.0001 * η * (b.quickExp a).hi ≤ 1e-23 * (b.quickExp a).hi := by gcongr; linarith
    linarith
  · have : (b.quickExp a).val ≤ (b.quickExp a).hi + 8.47e-5 * (b.quickExp a).hi := by unfold DD.val; tri
    tri

/-- What λ = √(Σ yⱼ²) needs, from a pair within 2^-90 of the sum. -/
theorem gaQuickRoot_near (b : Build) {z : DD ℝ} {s : ℝ} (o : z.Ok) (h : |z.val - s| ≤ 1 / 2 ^ 90 * s)
    (h₀ : 2 ^ (-600 : ℤ) ≤ z.hi) (h₁ : z.hi ≤ 2 ^ (600 : ℤ)) (s₀ : 0 < s) :
    (b.sqrtInv z).1.Ok ∧ (b.sqrtInv z).2.Ok ∧ |(b.sqrtInv z).1.val - √s| ≤ 1 / 2 ^ 88 * √s
      ∧ |(b.sqrtInv z).2.val - 1 / √s| ≤ 1 / 2 ^ 88 * (1 / √s) := by
  have hU := U_val
  obtain ⟨o₁, o₂, T₀, e₁, e₂⟩ := sqrtInv_near b o h₀ h₁
  have n := sqrt_near s₀ h (by norm_num)
  have S₀ := sqrt_pos.2 s₀
  set T := √z.val
  set S := √s
  have TS : T ≤ 1.0001 * S := by have := (abs_le.1 n).2; linarith
  refine ⟨o₁, o₂, ?_, ?_⟩
  · have : |(b.sqrtInv z).1.val - S| ≤ |(b.sqrtInv z).1.val - T| + |T - S| := by
      rw [show (b.sqrtInv z).1.val - S = ((b.sqrtInv z).1.val - T) + (T - S) by ring]; exact abs_add_le _ _
    rw [hU] at e₁; linarith
  · have q : 1 / T - 1 / S = -((T - S) * (1 / T) * (1 / S)) := by field_simp; ring
    have ST : S * (1 / S) = 1 := by field_simp
    have iT : 0 < 1 / T := by positivity
    have iS : 0 < 1 / S := by positivity
    have TS' : 1 / T ≤ 1.0002 * (1 / S) := by
      rw [mul_one_div, div_le_div_iff₀ T₀ S₀]; have := (abs_le.1 n).1; linarith
    have q' : |1 / T - 1 / S| ≤ 0.51 / 2 ^ 90 * (1 / S) := by
      rw [q, abs_neg, abs_mul, abs_mul, abs_of_pos iT, abs_of_pos iS]
      calc |T - S| * (1 / T) * (1 / S) ≤ 0.5006 * (1 / 2 ^ 90) * S * (1.0002 * (1 / S)) * (1 / S) := by gcongr
        _ = 0.5006 * (1 / 2 ^ 90) * 1.0002 * (S * (1 / S)) * (1 / S) := by ring
        _ ≤ _ := by rw [ST]; gcongr; norm_num
    have : |(b.sqrtInv z).2.val - 1 / S| ≤ |(b.sqrtInv z).2.val - 1 / T| + |1 / T - 1 / S| := by
      rw [show (b.sqrtInv z).2.val - 1 / S = ((b.sqrtInv z).2.val - 1 / T) + (1 / T - 1 / S) by ring]
      exact abs_add_le _ _
    rw [hU] at e₂; linarith

/-- **The quick pass**, for λ ≤ M and its pairs from `gaQuickRoot_near`: without a scalar part. -/
theorem gaQuick_near (b : Build) {l i : DD ℝ} {t M y : ℝ} (o : l.Ok) (p : i.Ok) (t₀ : 0 < t) (tM : t ≤ M) (M₁ : 1 ≤ M)
    (M₂ : M ≤ 1025) (h₁ : |l.val - t| ≤ 1 / 2 ^ 88 * t) (h₂ : |i.val - 1 / t| ≤ 1 / 2 ^ 88 * (1 / t)) (hy : IsDouble y)
    (yt : |y| ≤ t) :
    (b.gaQuickScalar none l).Near (cos t) (7.8e-20 + 1.2e-20 * M) 7.61e-5
      ∧ (b.gaQuickBlade none l i y).Near (y / t * sin t) (1.55e-19 + 1.2e-20 * M) 1.65e-4 := by
  have hη := η_pos
  have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
  have at₀ := abs_of_pos t₀
  obtain ⟨c, -⟩ := gaQuickTrig_near b true (M := M) o (by rwa [at₀]) (by rwa [at₀]) M₁ M₂
  obtain ⟨s, sl⟩ := gaQuickTrig_near b false (M := M) o (by rwa [at₀]) (by rwa [at₀]) M₁ M₂
  rw [ite_eq_left rfl, one_mul, sin_add_pi_div_two] at c
  rw [ite_eq_right (by decide), zero_mul, add_zero] at s
  obtain ⟨r₁, r₂, r₃⟩ := quickRatio_near b hy p t₀ yt h₂
  have n := quickTimesTight_near b (h := 1) (k := 1) (e := 7.8e-20 + 1.2e-20 * M) (w := sin t)
    (c := b.pairOf (b.gaQuickTrig false l)) one_pos r₁ r₂ r₃
    (by rw [abs_div, at₀]; exact div_le_one_of_le₀ yt t₀.le) s.p (sl.trans (by norm_num))
    (by have := s.pair b; linarith) ((abs_sin_le_one t).trans (by norm_num)) (by norm_num) (by linarith)
    (by norm_num)
  exact ⟨c, n.p, n.a, n.r, n.e, n.rest.trans (by linarith), n.err.trans (by linarith)⟩

/-- The same with a scalar part `a`: relatively to the high part of e^a, which is up to 2^110. -/
theorem gaQuick_scaled (b : Build) {l i : DD ℝ} {t M y a : ℝ} (o : l.Ok) (p : i.Ok) (t₀ : 0 < t) (tM : t ≤ M)
    (M₁ : 1 ≤ M) (M₂ : M ≤ 1025) (h₁ : |l.val - t| ≤ 1 / 2 ^ 88 * t) (h₂ : |i.val - 1 / t| ≤ 1 / 2 ^ 88 * (1 / t))
    (hy : IsDouble y) (yt : |y| ≤ t) (ha : IsDouble a) (ha' : |a| ≤ 700) (a₁ : (b.quickExp a).hi ≤ 2 ^ 110) :
    let h := (b.quickExp a).hi
    (b.gaQuickScalar (some a) l).Near (exp a * cos t) ((2.03e-19 + 1.21e-20 * M) * h + 80 * η) (1.62e-4 * h + 10 * η)
      ∧ (b.gaQuickBlade (some a) l i y).Near (y / t * (exp a * sin t)) ((2.8e-19 + 1.21e-20 * M) * h + 100 * η)
        (1.64e-4 * h + 10 * η) := by
  intro h
  have hU := U_val
  have hη := η_pos
  have at₀ := abs_of_pos t₀
  obtain ⟨c, cl⟩ := gaQuickTrig_near b true (M := M) o (by rwa [at₀]) (by rwa [at₀]) M₁ M₂
  obtain ⟨s, sl⟩ := gaQuickTrig_near b false (M := M) o (by rwa [at₀]) (by rwa [at₀]) M₁ M₂
  rw [ite_eq_left rfl, one_mul, sin_add_pi_div_two] at c
  rw [ite_eq_right (by decide), zero_mul, add_zero] at s
  obtain ⟨r₁, r₂, r₃⟩ := quickRatio_near b hy p t₀ yt h₂
  obtain ⟨C, h₀, X⟩ := gaQuickScale_near b ha ha' c cl (abs_cos_le_one t) (by linarith)
  obtain ⟨S, -, -⟩ := gaQuickScale_near b ha ha' s sl (abs_sin_le_one t) (by linarith)
  change 2 ^ (-1015 : ℤ) ≤ h at h₀
  change exp a ≤ 1.0001 * h at X
  have h₃ : 0 < h := lt_of_lt_of_le (by positivity) h₀
  have ηh : η ≤ 1e-9 * h := by
    calc η ≤ 1e-9 * 2 ^ (-1015 : ℤ) := by
          rw [show η = 2 ^ (-60 : ℤ) * 2 ^ (-1015 : ℤ) by unfold η; rw [← zpow_add₀ (by norm_num)]; norm_num]
          gcongr; norm_num
      _ ≤ _ := by gcongr
  have grow : (1.0001 * (7.8e-20 + 1.2e-20 * M) + 1.241e-19) * h ≤ (2.03e-19 + 1.21e-20 * M) * h :=
    mul_le_mul_of_nonneg_right (by linarith) h₃.le
  have rl := (rnd_bound b S.rest).2
  have n := quickTimesTight_near b (h := h) (k := 81) (e := 2.03e-19 + 1.21e-20 * M) (w := exp a * sin t)
    (c := b.pairOf (b.gaQuickScale (some a) (b.gaQuickTrig false l))) h₃ r₁ r₂ r₃
    (by rw [abs_div, at₀]; exact div_le_one_of_le₀ yt t₀.le) S.p
    (by refine rl.trans ?_; change (1 + U) * (1.62e-4 * h + 10 * η) + η ≤ _; rw [hU]; linarith)
    ((S.pair b).trans (by linarith))
    (by
      rw [abs_mul, abs_of_pos (exp_pos a)]
      calc exp a * |sin t| ≤ 1.0001 * h * 1 := by gcongr; exact abs_sin_le_one t
        _ ≤ _ := by linarith)
    (by norm_num) (by linarith) a₁
  refine ⟨⟨C.p, C.a, C.r, C.e, C.rest, C.err.trans (by linarith)⟩, n.p, n.a, n.r, n.e, n.rest, n.err.trans ?_⟩
  have : (2.03e-19 + 1.21e-20 * M + 7.6e-20) * h ≤ (2.8e-19 + 1.21e-20 * M) * h :=
    mul_le_mul_of_nonneg_right (by linarith) h₃.le
  linarith

/-- One blade: sin y and cos y themselves, times e^a. -/
theorem gaQuick_one (b : Build) (cosine : Bool) {y a : ℝ} (hy : IsDouble y) (hy' : |y| ≤ 1025) (ha : IsDouble a)
    (ha' : |a| ≤ 700) :
    let h := (b.quickExp a).hi
    (b.gaQuickScale (some a) (b.quickTrigParts cosine y)).Near (exp a * sin (y + (if cosine then 1 else 0) * (π / 2)))
      ((2.02e-19 + 3.2e-21 * max 1 |y|) * h + 80 * η) (1.62e-4 * h + 10 * η) := by
  intro h
  have hU := U_val
  have m₁ := le_max_left 1 |y|
  have m₂ : max 1 |y| ≤ 1025 := max_le (by norm_num) hy'
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := quickTrigParts_err b cosine hy (hy'.trans (by norm_num))
  obtain ⟨-, -, j₃, j₄⟩ := quickTrig_err b cosine hy (hy'.trans (by norm_num))
  set v := b.quickTrigParts cosine y
  change |(b.pairOf v).lo| ≤ _ at j₃
  have rest : |v.a * v.e + v.r| ≤ 7.61e-5 := by
    have q := b.rnd_err (v.a * v.e + v.r)
    change |b.rnd (v.a * v.e + v.r)| ≤ _ at j₃
    have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
    rw [hU] at q; tri
  obtain ⟨n, h₀, -⟩ := gaQuickScale_near b ha ha' (v := v) (e := 7.7e-20 + 3.1e-21 * max 1 |y|)
    ⟨k₁, k₂, k₃, k₄.trans (by norm_num), rest, k₅⟩ (j₃.trans (by norm_num)) (abs_sin_le_one _) (by linarith)
  have h₃ : 0 < h := lt_of_lt_of_le (by positivity) h₀
  refine ⟨n.p, n.a, n.r, n.e, n.rest, n.err.trans ?_⟩
  have : (1.0001 * (7.7e-20 + 3.1e-21 * max 1 |y|) + 1.241e-19) * h ≤ (2.02e-19 + 3.2e-21 * max 1 |y|) * h :=
    mul_le_mul_of_nonneg_right (by linarith) h₃.le
  linarith

end Libq
