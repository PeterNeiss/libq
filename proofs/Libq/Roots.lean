module

public import Libq.Round
public import Mathlib.Data.Nat.Size

/-!
# Integer roots

`isqrt` and `icbrt` (include/q/math/detail/adaptive.hpp) give the floor of √n and of ∛n, at every size:
Newton's iteration from above, seeded from the root of the top bits, and a digit-by-digit ∛ for one word.
-/

@[expose] public section

namespace Libq

/-! ## The code -/

/-- One step of Newton's iteration for the `N`-th root of `n`, `N` = 2 or 3. -/
def rootStep (N n x : ℕ) : ℕ := if N = 2 then (x + n / x) / 2 else (2 * x + n / (x * x)) / 3

/-- The steps until one does not go down (`isqrt64`, `iroot128`). -/
def rootLoop (N n x : ℕ) : ℕ := if rootStep N n x < x then rootLoop N n (rootStep N n x) else x
termination_by x

/-- `while (n < x^N) x -= 1`. -/
def rootDown (N n x : ℕ) : ℕ := if 0 < x ∧ n < x ^ N then rootDown N n (x - 1) else x
termination_by x

/-- `isqrt64`. -/
def isqrt64 (t : ℕ) : ℕ := if t < 2 then t else rootLoop 2 t (2 ^ ((t.size + 1) / 2))

/-- `icbrt64`, from bit `3k` down: the root so far and what is left of `t`. -/
def icbrtLoop : ℕ → ℕ → ℕ → ℕ
  | 0, y, _ => y
  | k + 1, y, t =>
    let y := 2 * y
    let b := 3 * y * (y + 1) + 1
    if b ≤ t / 2 ^ (3 * k) then icbrtLoop k (y + 1) (t - b * 2 ^ (3 * k)) else icbrtLoop k y t
def icbrt64 (t : ℕ) : ℕ := icbrtLoop 22 0 t

def iroot64 (N t : ℕ) : ℕ := if N = 2 then isqrt64 t else icbrt64 t

/-- `iroot_shift`: a multiple of `N` that leaves about `keep` bits. -/
def irootShift (N bw keep : ℕ) : ℕ := if N = 2 then (bw - keep + 1) / 2 * 2 else (bw - keep + 2) / 3 * 3

/-- `iroot128`. -/
def iroot128 (N t : ℕ) : ℕ :=
  if t < 2 ^ 64 then iroot64 N t
  else
    let sh := irootShift N t.size (if N = 2 then 62 else 63)
    rootLoop N t ((iroot64 N (t / 2 ^ sh) + 1) * 2 ^ (sh / N))

/-- `iroot` past two limbs: the steps that cover the root, `bits` of which the seed has. -/
def rootSteps (N n bw : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, bits, x => if bits < bw / N + 2 then rootSteps N n bw k (2 * bits) (rootStep N n x) else x
def iroot (N n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n.size ≤ 64 then iroot64 N n
  else
    let sh := if 126 < n.size then irootShift N n.size 126 else 0
    let r := iroot128 N (n / 2 ^ sh)
    if sh = 0 then r else rootDown N n (rootSteps N n n.size n.size (if N = 2 then 61 else 40) ((r + 1) * 2 ^ (sh / N)))

/-! ## They are the floor roots -/

/-- `r` is the floor of the `N`-th root of `n`. -/
def IsRoot (N n r : ℕ) : Prop := r ^ N ≤ n ∧ n < (r + 1) ^ N

theorem IsRoot.le {N n r x : ℕ} (h : IsRoot N n r) (hx : n < (x + 1) ^ N) : r ≤ x := by
  by_contra hc
  have : (x + 1) ^ N ≤ r ^ N := Nat.pow_le_pow_left (by omega) N
  have := h.1; omega

theorem exists_root {N : ℕ} (hN : N ≠ 0) (n : ℕ) : ∃ r, IsRoot N n r := by
  have ex : ∃ r, n < (r + 1) ^ N := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow hN _)⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
  · rw [h, zero_pow hN]; omega
  · have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    rw [Nat.sub_add_cancel h] at this; omega

/-- A step never goes below the root. -/
theorem rootStep_ge {N n r x : ℕ} (hN : N = 2 ∨ N = 3) (h : IsRoot N n r) (hx : 0 < x) : r ≤ rootStep N n x := by
  unfold rootStep
  rcases hN with rfl | rfl
  · rw [ite_eq_left rfl, Nat.le_div_iff_mul_le (by norm_num)]
    have key : 2 * r - x ≤ n / x := by
      rw [Nat.le_div_iff_mul_le hx]
      refine le_trans ?_ h.1
      rcases le_total (2 * r) x with c | c
      · rw [Nat.sub_eq_zero_of_le c]; simp
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le c
        have : 2 * r - x = d := by omega
        rw [this]; zify at hd ⊢; nlinarith [sq_nonneg ((r : ℤ) - x)]
    omega
  · rw [ite_eq_right (by norm_num), Nat.le_div_iff_mul_le (by norm_num)]
    have key : 3 * r - 2 * x ≤ n / (x * x) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      refine le_trans ?_ h.1
      rcases le_total (3 * r) (2 * x) with c | c
      · rw [Nat.sub_eq_zero_of_le c]; simp
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le c
        have : 3 * r - 2 * x = d := by omega
        rw [this]; zify at hd ⊢
        have e : (d : ℤ) = 3 * r - 2 * x := by linarith
        rw [e]
        nlinarith [mul_nonneg (sq_nonneg ((x : ℤ) - r)) (by positivity : (0 : ℤ) ≤ 2 * x + r)]
    omega

/-- Where a step does not go down, the root is reached. -/
theorem rootStep_stop {N n x : ℕ} (hN : N = 2 ∨ N = 3) (h : x ≤ rootStep N n x) : x ^ N ≤ n := by
  unfold rootStep at h
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rcases hN with rfl | rfl <;> simp
  rcases hN with rfl | rfl
  · rw [ite_eq_left rfl, Nat.le_div_iff_mul_le (by norm_num)] at h
    have : x ≤ n / x := by omega
    rw [Nat.le_div_iff_mul_le hx] at this
    rwa [sq]
  · rw [ite_eq_right (by norm_num), Nat.le_div_iff_mul_le (by norm_num)] at h
    have : x ≤ n / (x * x) := by omega
    rw [Nat.le_div_iff_mul_le (by positivity)] at this
    calc x ^ 3 = x * (x * x) := by ring
      _ ≤ n := this

theorem rootLoop_spec {N n r : ℕ} (hN : N = 2 ∨ N = 3) (h : IsRoot N n r) {x : ℕ} (hx : r ≤ x) :
    rootLoop N n x = r := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [rootLoop]
    split_ifs with c
    · exact ih _ c (rootStep_ge hN h (by omega))
    · exact le_antisymm (by
        by_contra hc
        have : (r + 1) ^ N ≤ x ^ N := Nat.pow_le_pow_left (by omega) N
        have := rootStep_stop hN (not_lt.1 c)
        have := h.2; omega) hx

theorem rootDown_spec {N n r : ℕ} (h : IsRoot N n r) {x : ℕ} (hx : r ≤ x) : rootDown N n x = r := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [rootDown]
    split_ifs with c
    · have : r ≠ x := fun e => by rw [← e] at c; have := h.1; omega
      exact ih _ (by omega) (by omega)
    · refine le_antisymm ?_ hx
      by_contra hc
      have : (r + 1) ^ N ≤ x ^ N := Nat.pow_le_pow_left (by omega) N
      have := h.2
      exact c ⟨by omega, by omega⟩

theorem isqrt64_spec {t r : ℕ} (h : IsRoot 2 t r) : isqrt64 t = r := by
  unfold isqrt64
  split_ifs with c
  · obtain ⟨h₁, h₂⟩ := h
    have : r < 2 := by nlinarith
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> omega
  · refine rootLoop_spec (.inl rfl) h (h.le ?_)
    calc t < 2 ^ t.size := Nat.lt_size_self t
      _ ≤ (2 ^ ((t.size + 1) / 2)) ^ 2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2

theorem icbrtLoop_spec {n : ℕ} (k : ℕ) {y t : ℕ} (h₁ : y ^ 3 * 2 ^ (3 * k) + t = n)
    (h₂ : n < (y + 1) ^ 3 * 2 ^ (3 * k)) :
    IsRoot 3 n (icbrtLoop k y t) := by
  induction k generalizing y t with
  | zero => unfold icbrtLoop; exact ⟨by simp at h₁; omega, by simpa using h₂⟩
  | succ k ih =>
    unfold icbrtLoop
    dsimp only
    have P : 0 < 2 ^ (3 * k) := by positivity
    have e : 2 ^ (3 * (k + 1)) = 8 * 2 ^ (3 * k) := by rw [mul_add, pow_add]; ring
    rw [e] at h₁ h₂
    set p := 2 ^ (3 * k)
    split_ifs with c
    · rw [Nat.le_div_iff_mul_le P] at c
      refine ih ?_ (by calc n < _ := h₂
                        _ = _ := by ring)
      have : (2 * y + 1) ^ 3 * p = y ^ 3 * (8 * p) + (3 * (2 * y) * (2 * y + 1) + 1) * p := by ring
      omega
    · rw [not_le, Nat.div_lt_iff_lt_mul P] at c
      refine ih (by rw [← h₁]; ring) ?_
      have : (2 * y + 1) ^ 3 * p = y ^ 3 * (8 * p) + (3 * (2 * y) * (2 * y + 1) + 1) * p := by ring
      omega

theorem icbrt64_spec {t : ℕ} (h : t < 2 ^ 64) : IsRoot 3 t (icbrt64 t) :=
  icbrtLoop_spec 22 (by simp) (by norm_num; omega)

theorem IsRoot.unique {N n r s : ℕ} (h : IsRoot N n r) (h' : IsRoot N n s) : r = s :=
  le_antisymm (h.le h'.2) (h'.le h.2)

theorem iroot64_spec {N t : ℕ} (hN : N = 2 ∨ N = 3) (h : t < 2 ^ 64) : IsRoot N t (iroot64 N t) := by
  unfold iroot64
  rcases hN with rfl | rfl
  · obtain ⟨r, hr⟩ := exists_root (N := 2) (by norm_num) t
    rw [ite_eq_left rfl, isqrt64_spec hr]; exact hr
  · rw [ite_eq_right (by norm_num)]; exact icbrt64_spec h

/-- The root of the top bits, one more, and shifted back, lies past the root. -/
theorem seed_ge {N n r s sh : ℕ} (hd : N ∣ sh) (h : IsRoot N n r) (hs : IsRoot N (n / 2 ^ sh) s) :
    r ≤ (s + 1) * 2 ^ (sh / N) := by
  by_contra hc
  have P : 0 < 2 ^ sh := by positivity
  have a : ((s + 1) * 2 ^ (sh / N)) ^ N ≤ r ^ N := Nat.pow_le_pow_left (by omega) N
  rw [mul_pow, ← pow_mul, Nat.div_mul_cancel hd] at a
  have b := (Nat.div_lt_iff_lt_mul P).1 hs.2
  have := h.1; omega

theorem irootShift_dvd {N bw keep : ℕ} (hN : N = 2 ∨ N = 3) : N ∣ irootShift N bw keep := by
  unfold irootShift; rcases hN with rfl | rfl <;> simp

/-- Enough top bits are left for one word, and for two. -/
theorem shift_lt {N t keep w : ℕ} (hN : N = 2 ∨ N = 3) (hk : keep ≤ w) (hs : keep ≤ t.size) :
    t / 2 ^ irootShift N t.size keep < 2 ^ w := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  refine lt_of_lt_of_le (Nat.lt_size_self t) (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold irootShift; rcases hN with rfl | rfl <;> simp <;> omega

theorem iroot128_spec {N t : ℕ} (hN : N = 2 ∨ N = 3) : IsRoot N t (iroot128 N t) := by
  have N₀ : N ≠ 0 := by rcases hN with rfl | rfl <;> norm_num
  unfold iroot128
  by_cases h : t < 2 ^ 64
  · rw [ite_eq_left h]; exact iroot64_spec hN h
  rw [ite_eq_right h]
  dsimp only
  have size : 64 < t.size := Nat.lt_size.2 (not_lt.1 h)
  obtain ⟨r, hr⟩ := exists_root N₀ t
  have k : (if N = 2 then 62 else 63) ≤ 64 := by split_ifs <;> norm_num
  generalize (if N = 2 then 62 else 63) = keep at *
  have top := iroot64_spec hN (shift_lt (w := 64) hN k (by omega) : t / 2 ^ irootShift N t.size keep < 2 ^ 64)
  rw [rootLoop_spec hN hr (seed_ge (irootShift_dvd hN) hr top)]
  exact hr

theorem rootSteps_ge {N n r : ℕ} (hN : N = 2 ∨ N = 3) (h : IsRoot N n r) (bw k : ℕ) {bits x : ℕ} (r₀ : 0 < r)
    (hx : r ≤ x) :
    r ≤ rootSteps N n bw k bits x := by
  induction k generalizing bits x with
  | zero => exact hx
  | succ k ih =>
    unfold rootSteps
    split_ifs
    · exact ih (rootStep_ge hN h (by omega))
    · exact hx

/-- **The integer roots are floor roots**, at every size. -/
theorem iroot_spec {N : ℕ} (hN : N = 2 ∨ N = 3) (n : ℕ) : IsRoot N n (iroot N n) := by
  have N₀ : N ≠ 0 := by rcases hN with rfl | rfl <;> norm_num
  unfold iroot
  by_cases h₀ : n = 0
  · rw [ite_eq_left h₀, h₀]; exact ⟨by rw [zero_pow N₀], by simp⟩
  rw [ite_eq_right h₀]
  by_cases h₁ : n.size ≤ 64
  · rw [ite_eq_left h₁]
    exact iroot64_spec hN (lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) h₁))
  rw [ite_eq_right h₁]
  dsimp only
  have dv : N ∣ if 126 < n.size then irootShift N n.size 126 else 0 := by
    split_ifs; exacts [irootShift_dvd hN, dvd_zero N]
  generalize (if 126 < n.size then irootShift N n.size 126 else 0) = sh at *
  by_cases h₂ : sh = 0
  · rw [ite_eq_left h₂, h₂, pow_zero, Nat.div_one]; exact iroot128_spec hN
  rw [ite_eq_right h₂]
  obtain ⟨r, hr⟩ := exists_root N₀ n
  have r₀ : 0 < r := Nat.pos_of_ne_zero fun e => by rw [e] at hr; have := hr.2; simp at this; omega
  rw [rootDown_spec hr (rootSteps_ge hN hr _ _ r₀ (seed_ge dv hr (iroot128_spec hN)))]
  exact hr

end Libq
