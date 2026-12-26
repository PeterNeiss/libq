module

public import Libq.SqrtCall

/-!
# sqrt decided in integers

`exact_sqrt` (include/q/math/detail/tiers.hpp): the result's index is the root of a fraction X = i·N/D, or half of it for a
mode to the nearest. A rounded root is at most one off ⌊√X⌋, and the remainder X − ⌊√X⌋² tells which and whether the root is
exact. So the answer is the correctly rounded one, and the same in every build.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- The index of the result from n = ⌊√X⌋ and whether √X = n: of √X itself, or of √X/2 for a mode to the nearest. -/
def rootIndex (m : Mode) (n : ℤ) (whole : Bool) : ℤ :=
  match m with
  | .nearest => (n + 1) / 2
  | .halfEven => if whole ∧ n % 2 = 1 ∧ (n + 1) / 2 % 2 = 1 then (n + 1) / 2 - 1 else (n + 1) / 2
  | .ceil => if whole then n else n + 1
  | _ => n

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorRing α] (b : Machine α)

/-- ⌊√X⌋ and the remainder of ⌊X⌋, in the 64 bits that the code computes it in. -/
def exactSqrtRoot (dyadic : Bool) (i N D : ℕ) : ℤ × ℤ :=
  let t := ⌊b.root (b.rnd ((i : α) * ((N : α) / D)))⌋
  let r := Int.bmod (((i * N / D : ℕ) : ℤ) - t * t) (2 ^ 64)
  let v := if r < 0 then (t - 1, r + (2 * (t - 1) + 1)) else (t, r)
  if dyadic = false ∧ 2 * v.1 < v.2 then (v.1 + 1, v.2 - (2 * v.1 + 1)) else v
def exactSqrtIndex (m : Mode) (dyadic : Bool) (i N D : ℕ) : ℤ :=
  let v := b.exactSqrtRoot dyadic i N D
  rootIndex m v.1 (v.2 = 0 ∧ D ∣ i * N)

end Machine

/-- `exact_sqrt::exists`: an index that is a double, and a root of at most 2^53 from an exact X, or of 2^52. -/
def ExactSqrtFits (dyadic : Bool) (i N D : ℕ) : Prop :=
  i ≤ 2 ^ 53 ∧ 0 < D ∧ if dyadic then (∃ a c : ℕ, N = 2 ^ a ∧ D = 2 ^ c ∧ c ≤ 1000) ∧ i * N ≤ 2 ^ 106 * D
    else D = 1 ∧ N < 2 ^ 53 ∧ i * N ≤ 2 ^ 104

/-! ## The root -/

/-- From a guess at most one off, up only where the code looks for it. -/
theorem exactSqrt_step {dyadic : Bool} {t n x : ℤ} (n₀ : 0 ≤ n) (n₁ : n ≤ 2 ^ 53) (lo : n * n ≤ x) (hi : x < (n + 1) * (n + 1))
    (t₁ : t ≤ n + 1) (t₀ : if dyadic then n ≤ t else n - 1 ≤ t) (tp : 0 ≤ t) :
    let r := Int.bmod (x - t * t) (2 ^ 64)
    let v := if r < 0 then (t - 1, r + (2 * (t - 1) + 1)) else (t, r)
    (if dyadic = false ∧ 2 * v.1 < v.2 then (v.1 + 1, v.2 - (2 * v.1 + 1)) else v) = (n, x - n * n) := by
  have small : Int.bmod (x - t * t) (2 ^ 64) = x - t * t := by
    refine Int.bmod_eq_of_le_mul_two ?_ ?_ <;> push_cast
    · nlinarith
    · have : n - 1 ≤ t := by split_ifs at t₀ <;> omega
      rcases eq_or_lt_of_le this with e | l
      · rw [← e]; nlinarith
      · nlinarith
  intro r v
  have er : r = x - t * t := small
  rcases (by split_ifs at t₀ <;> omega : t = n + 1 ∨ t = n ∨ t = n - 1) with h | h | h
  · have neg : r < 0 := by rw [er, h]; linarith
    have ev : v = (n, x - n * n) := by
      change (if r < 0 then _ else _) = _
      rw [ite_eq_left neg, er, h]; ext <;> dsimp only <;> ring
    rw [ev]
    exact ite_eq_right (by rintro ⟨-, g⟩; dsimp only at g; linarith)
  · have pos : ¬r < 0 := by rw [er, h]; linarith
    have ev : v = (n, x - n * n) := by
      change (if r < 0 then _ else _) = _
      rw [ite_eq_right pos, er, h]
    rw [ev]
    exact ite_eq_right (by rintro ⟨-, g⟩; dsimp only at g; linarith)
  · have hd : dyadic = false := by
      cases dyadic
      · rfl
      · simp only [↓reduceIte] at t₀; omega
    have pos : ¬r < 0 := by rw [er, h]; nlinarith
    have ev : v = (n - 1, x - (n - 1) * (n - 1)) := by
      change (if r < 0 then _ else _) = _
      rw [ite_eq_right pos, er, h]
    rw [ev]
    dsimp only
    rw [ite_eq_left ⟨hd, by nlinarith⟩]
    ext <;> dsimp only <;> ring

/-- **The rounded root is at most one off.** -/
theorem exactSqrtRoot_eq (b : Build) {dyadic : Bool} {i N D : ℕ} (h : ExactSqrtFits dyadic i N D) :
    b.exactSqrtRoot dyadic i N D
      = (((i * N / D).sqrt : ℤ), ((i * N / D : ℕ) : ℤ) - ((i * N / D).sqrt : ℤ) * ((i * N / D).sqrt : ℤ)) := by
  obtain ⟨hi, hD, h⟩ := h
  have D₀ : (0 : ℝ) < D := by exact_mod_cast hD
  set X : ℝ := i * ((N : ℝ) / D) with hX
  have X₀ : 0 ≤ X := by positivity
  set x := i * N / D with hx
  set n := x.sqrt
  have s₁ : n * n ≤ x := Nat.sqrt_le x
  have s₂ : x < (n + 1) * (n + 1) := Nat.lt_succ_sqrt x
  have x₁ : (x : ℝ) ≤ X := by
    have : ((x * D : ℕ) : ℝ) ≤ ((i * N : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (i * N) D
    push_cast at this
    rw [hX, ← mul_div_assoc, le_div_iff₀ D₀]; exact this
  have x₂ : X < x + 1 := by
    have : ((i * N : ℕ) : ℝ) < (((x + 1) * D : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := i * N) (b := D) hD
      exact_mod_cast (by rw [add_mul, one_mul]; exact this : i * N < (x + 1) * D)
    push_cast at this
    rw [hX, ← mul_div_assoc, div_lt_iff₀ D₀]; exact this
  have T₁ : (n : ℝ) ≤ √X := by
    refine le_sqrt_of_sq_le (le_trans ?_ x₁)
    rw [sq]; exact_mod_cast s₁
  have T₂ : √X < n + 1 := by
    rw [sqrt_lt' (by positivity), sq]
    have : ((x : ℝ) + 1) ≤ (n + 1) * (n + 1) := by exact_mod_cast s₂
    linarith
  -- integers up to 2^53 are doubles
  have keep : ∀ m : ℤ, |m| ≤ 2 ^ 53 → b.rnd (m : ℝ) = m := fun m h => b.rnd_eq (isDouble_int h)
  set s := b.root (b.rnd X) with hs
  have es : s = b.rnd √(b.rnd X) := b.root_eq _
  have s₀ : 0 ≤ s := by rw [es]; exact b.rnd_nonneg (sqrt_nonneg _)
  have fin : (n : ℤ) ≤ 2 ^ 53 → ⌊s⌋ ≤ (n : ℤ) + 1 → (if dyadic then (n : ℤ) ≤ ⌊s⌋ else (n : ℤ) - 1 ≤ ⌊s⌋) →
      b.exactSqrtRoot dyadic i N D = ((n : ℤ), (x : ℤ) - (n : ℤ) * n) := fun n₁ f₁ f₂ =>
    exactSqrt_step (by positivity) n₁ (by exact_mod_cast s₁) (by exact_mod_cast s₂) f₁ f₂ (Int.floor_nonneg.2 s₀)
  cases dyadic with
  | true =>
    simp only [↓reduceIte] at h fin
    obtain ⟨⟨a, c, rfl, rfl, hc⟩, top⟩ := h
    -- X is a double
    have dX : IsDouble X := by
      have e : X = ((i : ℤ) : ℝ) * 2 ^ ((a : ℤ) - c) := by
        rw [hX, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]; push_cast; rfl
      rw [e]
      exact isDouble_of_le (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi) (by omega)
    rw [b.rnd_eq dX] at es
    have Xt : X ≤ (2 ^ 53) ^ 2 := by
      have : ((i * 2 ^ a : ℕ) : ℝ) ≤ ((2 ^ 106 * 2 ^ c : ℕ) : ℝ) := by exact_mod_cast top
      push_cast at this
      rw [hX, ← mul_div_assoc]; push_cast
      rw [div_le_iff₀ (by positivity)]; norm_num at this ⊢; exact this
    have T₃ : √X ≤ 2 ^ 53 := by rw [sqrt_le_left (by positivity)]; exact Xt
    have n₁ : (n : ℤ) ≤ 2 ^ 53 := by exact_mod_cast T₁.trans T₃
    have low : (n : ℝ) ≤ s := by
      have := b.rnd_mono T₁
      have k := keep n (by rw [abs_of_nonneg (by positivity)]; exact n₁)
      rw [Int.cast_natCast] at k
      rwa [k, ← es] at this
    refine fin n₁ ?_ (Int.le_floor.2 (by exact_mod_cast low))
    rcases eq_or_lt_of_le n₁ with e | l
    · have : s ≤ 2 ^ 53 := by
        have := b.rnd_mono T₃
        have k := keep (2 ^ 53) (by norm_num)
        simp only [Int.cast_pow, Int.cast_ofNat] at k
        rwa [k, ← es] at this
      have : ⌊s⌋ ≤ 2 ^ 53 := by
        have := (Int.floor_le s).trans this
        exact_mod_cast this
      omega
    · have := b.rnd_mono T₂.le
      have k := keep (n + 1) (by rw [abs_of_nonneg (by positivity)]; omega)
      push_cast at k
      rw [k, ← es] at this
      have := (Int.floor_le s).trans this
      exact_mod_cast this
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h fin
    obtain ⟨rfl, -, top⟩ := h
    have xe : (x : ℝ) = X := by rw [hx, hX, Nat.div_one]; push_cast; ring
    have T₃ : √X ≤ 2 ^ 52 := by
      rw [sqrt_le_left (by positivity), ← xe]
      have : x ≤ 2 ^ 104 := by rw [hx, Nat.div_one]; exact top
      calc (x : ℝ) ≤ 2 ^ 104 := by exact_mod_cast this
        _ = _ := by norm_num
    have n₁ : (n : ℤ) ≤ 2 ^ 53 := by
      have : (n : ℝ) ≤ 2 ^ 53 := T₁.trans (T₃.trans (by norm_num))
      exact_mod_cast this
    have hU := U_val
    have ηs : η ≤ 1 / 10 ^ 60 := by have := η_le_200; norm_num at this ⊢; linarith
    -- what is read, and its root
    have near : |√(b.rnd X) - √X| ≤ 0.2504 := by
      rcases Nat.eq_zero_or_pos x with z | p
      · rw [← xe, z, Nat.cast_zero, b.rnd_zero]; norm_num
      have one : (1 : ℝ) ≤ X := by rw [← xe]; exact_mod_cast p
      have r : |b.rnd X - X| ≤ 1.0001 * U * X := by
        have := b.rnd_err X
        rw [abs_of_nonneg X₀] at this
        rw [hU] at *; norm_num at *; linarith
      refine (sqrt_near (by linarith) r (by rw [hU]; norm_num)).trans ?_
      calc 0.5006 * (1.0001 * U) * √X ≤ 0.5006 * (1.0001 * U) * 2 ^ 52 := by have := U_pos; gcongr
        _ ≤ _ := by rw [hU]; norm_num
    have near' : |s - √(b.rnd X)| ≤ 0.5001 := by
      have r := b.rnd_err √(b.rnd X)
      rw [← es, abs_of_nonneg (sqrt_nonneg _)] at r
      have := (abs_le.1 near).2
      rw [hU] at r; norm_num at *; linarith
    have ⟨a₁, a₂⟩ := abs_le.1 near
    have ⟨a₃, a₄⟩ := abs_le.1 near'
    refine fin n₁ ?_ (Int.le_floor.2 (by push_cast; linarith))
    have : ⌊s⌋ < (n : ℤ) + 2 := Int.floor_lt.2 (by push_cast; linarith)
    omega

/-! ## The index -/

/-- What a mode rounds: √X, or half of it. -/
noncomputable def rootArg (m : Mode) (T : ℝ) : ℝ := if m.isNearest then T / 2 else T

theorem round_root_inside (m : Mode) {n : ℤ} (n₀ : 0 ≤ n) {T : ℝ} (h₁ : (n : ℝ) < T) (h₂ : T < n + 1) :
    round m (rootArg m T) = rootIndex m n false := by
  have dir : ∀ m : Mode, m.isNearest = false → round m T = m.fromFloor n := fun m hm => round_inside hm h₁ h₂
  have near : ∀ m : Mode, m.isNearest = true → round m (T / 2) = (n + 1) / 2 := fun m hm => by
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> push_cast at h₁ h₂
    · rw [round_near hm (j := k) (by rw [abs_lt]; constructor <;> linarith)]; omega
    · rw [round_near hm (j := k + 1) (by rw [abs_lt]; push_cast; constructor <;> linarith)]; omega
  unfold rootArg
  cases m <;> simp only [Mode.isNearest, Bool.false_eq_true, ↓reduceIte, rootIndex, false_and]
  · rw [dir _ rfl]; exact ite_eq_right (by omega)
  · exact near _ rfl
  · exact dir _ rfl
  · exact dir _ rfl
  · exact near _ rfl

theorem round_root_whole (m : Mode) {n : ℤ} (n₀ : 0 ≤ n) : round m (rootArg m n) = rootIndex m n true := by
  unfold rootArg
  cases m <;> simp only [Mode.isNearest, Bool.false_eq_true, ↓reduceIte, rootIndex, true_and]
  · exact round_int _ n
  · rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> push_cast
    · rw [mul_div_cancel_left₀ _ two_ne_zero, round_int]; omega
    · rw [show (2 * (k : ℝ) + 1) / 2 = k + 1 / 2 by ring, round_tie_nearest_nonneg (by omega)]; omega
  · exact round_int _ n
  · exact round_int _ n
  · rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> push_cast
    · rw [mul_div_cancel_left₀ _ two_ne_zero, round_int, ite_eq_right (by omega)]; omega
    · rw [show (2 * (k : ℝ) + 1) / 2 = k + 1 / 2 by ring, round_tie_halfEven]
      split_ifs with a c c <;> rw [Int.even_iff] at a <;> omega

/-- **The index of the root of X = i·N/D**, correctly rounded, in every build. -/
theorem exactSqrtIndex_eq (b : Build) (m : Mode) {dyadic : Bool} {i N D : ℕ} (h : ExactSqrtFits dyadic i N D) :
    b.exactSqrtIndex m dyadic i N D = round m (rootArg m √((i * N : ℕ) / D : ℝ)) := by
  have hD := h.2.1
  have D₀ : (0 : ℝ) < D := by exact_mod_cast hD
  unfold Machine.exactSqrtIndex
  rw [exactSqrtRoot_eq b h]
  dsimp only
  set x := i * N / D with hx
  set n := x.sqrt
  have s₁ : n * n ≤ x := Nat.sqrt_le x
  have s₂ : x < (n + 1) * (n + 1) := Nat.lt_succ_sqrt x
  have dm := Nat.div_add_mod (i * N) D
  have ml := Nat.mod_lt (i * N) hD
  rw [← hx] at dm
  by_cases w : (x : ℤ) - (n : ℤ) * n = 0 ∧ D ∣ i * N
  · have e : x = n * n := by have := w.1; exact_mod_cast (by linarith : (x : ℤ) = n * n)
    have r : ((i * N : ℕ) : ℝ) / D = (n : ℝ) * n := by
      rw [div_eq_iff D₀.ne', ← dm, Nat.dvd_iff_mod_eq_zero.1 w.2, e]; push_cast; ring
    rw [r, sqrt_mul_self (by positivity), show (n : ℝ) = ((n : ℤ) : ℝ) by push_cast; rfl, round_root_whole m (by positivity)]
    simp only [w, and_self, decide_true]
  · have strict : ((n * n * D : ℕ) : ℝ) < ((i * N : ℕ) : ℝ) := by
      have : n * n * D < i * N := by
        rcases eq_or_lt_of_le s₁ with e | l
        · have : i * N % D ≠ 0 := fun z => w ⟨by rw [← e]; push_cast; ring, Nat.dvd_of_mod_eq_zero z⟩
          rw [e, ← dm, mul_comm]; omega
        · have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt l)
          rw [Nat.succ_mul] at this
          rw [← dm, mul_comm D x]; omega
      exact_mod_cast this
    have below : ((i * N : ℕ) : ℝ) < (((n + 1) * (n + 1) * D : ℕ) : ℝ) := by
      have : i * N < (n + 1) * (n + 1) * D := by
        have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt s₂)
        rw [Nat.succ_mul] at this
        rw [← dm, mul_comm D x]; omega
      exact_mod_cast this
    push_cast at strict below
    have T₁ : ((n : ℤ) : ℝ) < √((i * N : ℕ) / D : ℝ) := by
      rw [lt_sqrt (by positivity), lt_div_iff₀ D₀]; push_cast; nlinarith
    have T₂ : √((i * N : ℕ) / D : ℝ) < ((n : ℤ) : ℝ) + 1 := by
      rw [sqrt_lt' (by positivity), div_lt_iff₀ D₀]; push_cast; nlinarith
    rw [round_root_inside m (by positivity) T₁ T₂]
    simp only [w, decide_false]

/-! ## The call -/

/-- The core's interval decides where every value next to the true one rounds the same way. -/
theorem decide_const {o : Out} {y : ℝ} {a : Approx} (hh : a.Holds y) (ne : a.error ≠ 2 ^ 64 - 1) {j : ℤ}
    (h : ∀ y' : ℝ, |y' - y| ≤ 2 * (a.error : ℝ) * 2 ^ (-a.scale) → round o.mode (o.index y') = j) : (o.decide a).isSome := by
  have hs : (0 : ℝ) < 2 ^ (-a.scale) := by positivity
  obtain ⟨l₁, l₂⟩ := hh.le
  have lo := h (((a.value - a.error : ℤ) : ℝ) * 2 ^ (-a.scale))
    (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
  have hi := h (((a.value + a.error : ℤ) : ℝ) * 2 ^ (-a.scale))
    (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
  rw [← o.exactIndex_eq] at lo hi
  unfold Out.decide
  rw [lo, hi]
  split_ifs <;> simp_all

/-- Without an exact result the root is no fraction. -/
theorem sqrtExact_none {x r : ℚ} (h : sqrtExact x = none) : r * r ≠ x := fun e => by
  have key : x.num.natAbs * x.den = (r.num.natAbs * r.den) ^ 2 := by
    rw [← e, Rat.mul_self_num, Rat.mul_self_den, Int.natAbs_mul]; ring
  have s := iroot_spec (.inl rfl : 2 = 2 ∨ 2 = 3) (x.num.natAbs * x.den)
  have : iroot 2 (x.num.natAbs * x.den) = r.num.natAbs * r.den := by
    obtain ⟨h₁, h₂⟩ := s
    rw [key] at h₁ h₂ ⊢
    have a := lt_of_pow_lt_pow_left₀ 2 (by positivity) h₂
    have c := (Nat.pow_le_pow_iff_left (by norm_num)).1 h₁
    omega
  unfold sqrtExact at h
  dsimp only at h
  rw [this] at h
  simp [key, sq] at h

/-- The index of √x is what the mode rounds of √X. -/
theorem sqrt_index (o : Out) {x X : ℝ} (hx : 0 ≤ x) (hX : X = (if o.mode.isNearest then 4 else 1) * x * o.factor ^ 2) :
    √X = √x * ((if o.mode.isNearest then 2 else 1) * o.factor)
      ∧ ∀ y : ℝ, o.index y = rootArg o.mode (y * ((if o.mode.isNearest then 2 else 1) * o.factor)) := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  constructor
  · rw [hX]
    split_ifs
    · rw [show (4 : ℝ) * x * o.factor ^ 2 = x * (2 * o.factor) ^ 2 by ring, sqrt_mul hx, sqrt_sq (by positivity)]
    · rw [show (1 : ℝ) * x * o.factor ^ 2 = x * (1 * o.factor) ^ 2 by ring, sqrt_mul hx, sqrt_sq (by positivity)]
  · intro y
    unfold rootArg
    rw [o.index_eq]
    split_ifs <;> ring

/-- **`exact_sqrt` stores the same result as the integer path**, for x held as the index i, where i·N/D is x·(q/p)², or four
times that for a mode to the nearest. Some precision V of the integer path resolves a root that is no fraction: M is a bound
of √X. -/
theorem exactSqrt_determinism {o : Out} {inRange : Bool} {x : ℚ} (hx : 0 ≤ x) (hr : inRange = true → o.Holds √(x : ℝ)) {near W : ℕ}
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dyadic : Bool} {i N D : ℕ} (fits : ExactSqrtFits dyadic i N D)
    (hX : ((i * N : ℕ) : ℝ) / D = (if o.mode.isNearest then 4 else 1) * x * o.factor ^ 2)
    {V : ℕ} (hV : V ∈ precisions W (3 * near / 2 - 24)) {M : ℝ} (hM : √(((i * N : ℕ) : ℝ) / D) ≤ M)
    (wide : 8 * o.factor * D * (M + 1) ≤ 2 ^ V) {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (sqrtCall x near W quick).tableEntry o n = some s)
      ∨ o.finish inRange (b.exactSqrtIndex o.mode dyadic i N D) = some s)
    (b₁ b₂ : Build) : (sqrtCall x near W quick).result o fast b₁ = (sqrtCall x near W quick).result o fast b₂ := by
  have x₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  obtain ⟨e₁, e₂⟩ := sqrt_index o x₀ hX
  have right : ∀ b : Build, b.exactSqrtIndex o.mode dyadic i N D = round o.mode (o.index √(x : ℝ)) := fun b => by
    rw [exactSqrtIndex_eq b o.mode fits, e₁, e₂]
  have D₀ : (0 : ℝ) < D := by exact_mod_cast fits.2.1
  have resolves : (sqrtCall x near W quick).exact = none → o.Resolves (sqrtCall x near W quick).steps √(x : ℝ) := fun hz => by
    refine .inl ⟨⟨sqrtCore x V, (quick V).quick, (quick V).K, (quick V).Q, (quick V).shift, false⟩,
      List.mem_map.2 ⟨V, hV, rfl⟩, settles rfl ?_⟩
    obtain ⟨hh, er, sc⟩ := sqrtCore_unit hx rfl V
    set X : ℝ := ((i * N : ℕ) : ℝ) / D with eX
    have X₀ : 0 ≤ X := by positivity
    have T₀ := sqrt_nonneg X
    have TT := mul_self_sqrt X₀
    set T := √X
    -- √X is no integer
    have no : ∀ n : ℕ, T ≠ n := fun n h => by
      set k : ℚ := if o.mode.isNearest then 2 else 1 with hk
      have k₀ : 0 < k := by rw [hk]; split_ifs <;> norm_num
      have kc : ((k : ℚ) : ℝ) = if o.mode.isNearest then 2 else 1 := by rw [hk]; split_ifs <;> norm_num
      have q₀ : (0 : ℚ) < o.q := by exact_mod_cast o.hq
      have p₀ : (0 : ℚ) < o.p := by exact_mod_cast o.hp
      refine sqrtExact_none (x := x) (r := n * o.p / (k * o.q)) hz ?_
      have r : √(x : ℝ) = ((n * o.p / (k * o.q) : ℚ) : ℝ) := by
        have q₁ : (0 : ℝ) < o.q := by exact_mod_cast o.hq
        have p₁ : (0 : ℝ) < o.p := by exact_mod_cast o.hp
        have k₁ : (0 : ℝ) < ((k : ℚ) : ℝ) := by exact_mod_cast k₀
        rw [h, ← kc] at e₁
        unfold Out.factor at e₁
        push_cast
        rw [e₁]; field_simp
      have := mul_self_sqrt x₀
      rw [r] at this
      exact_mod_cast this
    obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, (n : ℝ) < T ∧ T < n + 1 :=
      ⟨⌊T⌋₊, lt_of_le_of_ne (Nat.floor_le T₀) (no _).symm, Nat.lt_floor_add_one T⟩
    have n₀ : (0 : ℝ) ≤ n := by positivity
    -- so it keeps a distance from both next to it
    have M₀ : 0 ≤ M := T₀.trans hM
    have unit : ∀ z : ℤ, 0 < (z : ℝ) / D → 1 / D ≤ (z : ℝ) / D := fun z h => by
      have : 0 < (z : ℝ) := (div_pos_iff_of_pos_right D₀).1 h
      have : (1 : ℝ) ≤ z := by exact_mod_cast (by exact_mod_cast this : 0 < z)
      gcongr
    have down : 1 / D ≤ X - n * n := by
      have e : X - n * n = ((i * N - n * n * D : ℤ) : ℝ) / D := by rw [eX]; push_cast; field_simp
      rw [e]; refine unit _ ?_; rw [← e]; nlinarith
    have up : 1 / D ≤ (n + 1) * (n + 1) - X := by
      have e : (n + 1) * (n + 1) - X = (((n + 1) * (n + 1) * D - i * N : ℤ) : ℝ) / D := by rw [eX]; push_cast; field_simp
      rw [e]; refine unit _ ?_; rw [← e]; nlinarith
    set δ : ℝ := 1 / (8 * D * (M + 1)) with hδ
    have δ₀ : 0 < δ := by positivity
    have δD : δ * (8 * (M + 1)) = 1 / D := by rw [hδ]; field_simp
    have a₁ : n + δ < T := by nlinarith
    have a₂ : T + δ < n + 1 := by nlinarith
    refine decide_const hh (by rw [er]; norm_num) (j := rootIndex o.mode n false) fun y' h => ?_
    rw [e₂]
    set k : ℝ := if o.mode.isNearest then 2 else 1 with hk
    have k₀ : 0 < k := by rw [hk]; split_ifs <;> norm_num
    have k₂ : k ≤ 2 := by rw [hk]; split_ifs <;> norm_num
    have move : |y' * (k * o.factor) - T| ≤ δ := by
      rw [e₁, ← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < k * o.factor)]
      rw [er, sc, zpow_neg, zpow_natCast] at h
      have P : (0 : ℝ) < 2 ^ V := by positivity
      calc _ ≤ 2 * ((1 : ℕ) : ℝ) * (2 ^ (V + 2))⁻¹ * (2 * o.factor) := by gcongr
        _ = o.factor / 2 ^ V := by rw [pow_add]; push_cast; field_simp
        _ ≤ δ := by
          rw [hδ, div_le_div_iff₀ P (by positivity)]; linarith
    obtain ⟨m₁, m₂⟩ := abs_le.1 move
    exact round_root_inside o.mode (by positivity) (by push_cast; linarith) (by push_cast; linarith)
  refine determinism (attempts := fun _ => [.past (round o.mode (o.index √(x : ℝ)))])
    ⟨fun b s h => (hf b s h).imp id fun h => ⟨_, List.mem_singleton.2 rfl, _, rfl, ?_⟩, fun r h => sqrtExact_spec hx h,
      fun s h j hj => ?_, fun b a h => ?_, fun _ _ _ _ => resolves⟩ b₁ b₂
  · rw [right b] at h
    cases hi : inRange with
    | false => rwa [hi] at h
    | true =>
      obtain ⟨h₁, h₂⟩ := hr hi
      have a := round_mono o.mode h₁
      have c := round_mono o.mode h₂
      rw [round_int] at a c
      change o.finish false _ = _
      rw [← h]
      unfold Out.finish
      rw [ite_eq_left (.inr ⟨a, c⟩), ite_eq_left (.inr ⟨a, c⟩)]
  · obtain ⟨V, -, rfl⟩ := List.mem_map.1 h
    refine o.settle_sound ?_ (sqrtCore_holds hx V) hj
    exact hq V
  · rw [List.mem_singleton.1 h]
    exact ⟨by simp [Attempt.inRange], rfl⟩

end Libq
