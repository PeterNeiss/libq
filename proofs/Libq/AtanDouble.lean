module

public import Libq.InvHypDouble
public import Libq.AtanCore
public import Libq.AtanFit

/-!
# atan and atan2 on the double tier

`atan_k` (include/q/math/detail/fp.hpp): the angle of n/d ≤ 1 from the minimax fit of atan t / t, where n/d past
tan(π/12) is first moved by the π/6 addition formula, and n/d > 1 through π/2 − atan(d/n). `atan` is the angle of |x|
over 1 with x's sign; `atan2` that of |y| over |x|, by quadrant.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The constants -/

/-- `pi_double`, `pi_sixth`, `inv_sqrt3`, `tan_pi12` (fp.hpp). -/
def piDouble : ℚ := 0x1921fb54442d18 / 2 ^ 51
def piSixth : ℚ := 0x10c152382d7366 / 2 ^ 53
def invSqrt3 : ℚ := 0x1279a74590331c / 2 ^ 53
def tanPi12 : ℚ := 0x1126145e9ecd56 / 2 ^ 54

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `atan_k::core`: `fma(t, horner(t·t, fit), off)`. -/
def atanCore (N : ℕ) (t off : α) : α :=
  b.rnd (t * b.horner (fun k => (((atanFit N).at k : ℚ) : α)) (b.rnd (t * t)) N 0 + off)

/-- atan(lo/hi) for 0 ≤ lo ≤ hi, hi > 0, by paths: the proofs' form of `atan_k::ratio` (`atanSelect_eq`). -/
def atanReduced (N : ℕ) (lo hi : α) : α :=
  if b.rnd ((tanPi12 : α) * hi) < lo then
    b.atanCore N (b.rnd (b.rnd (lo - (invSqrt3 : α) * hi) / b.rnd (hi + (invSqrt3 : α) * lo))) (piSixth : α)
  else b.atanCore N (b.rnd (lo / hi)) 0

/-- atan(n/d) for n, d ≥ 0, not both 0, by paths. -/
def atanRatio (N : ℕ) (n d : α) : α := if d < n then b.rnd ((piHalfHi : α) - b.atanReduced N d n) else b.atanReduced N n d

/-- `atan_k::ratio`: the same without a branch. The π/6 step and the swap are 0 or 1, so c and the offset are their
products with the constants (exact), and π/2 − r is one fma. -/
def atanSelect (N : ℕ) (n d : α) : α :=
  let lo := if n < d then n else d
  let hi := if n < d then d else n
  let step : α := if b.rnd ((tanPi12 : α) * hi) < lo then 1 else 0
  let swap : α := if d < n then 1 else 0
  let c := step * (invSqrt3 : α)
  let r := b.atanCore N (b.rnd (b.rnd (lo - c * hi) / b.rnd (hi + c * lo))) (step * (piSixth : α))
  b.rnd ((1 - 2 * swap) * r + swap * (piHalfHi : α))

/-- `atan_k::value`: the angle of |x| over 1, signed. -/
def atanValue (N : ℕ) (x : α) : α := Machine.signed x (b.atanSelect N |x| 1)

/-- `atan_k::atan2`, with π − r for x < 0 as one fma. -/
def atan2Value (N : ℕ) (y x : α) : α :=
  if x = 0 then (if 0 < y then (piHalfHi : α) else if y < 0 then -(piHalfHi : α) else 0)
  else
    let r := b.atanSelect N |y| |x|
    let w : α := if x < 0 then 1 else 0
    let q := b.rnd ((1 - 2 * w) * r + w * (piDouble : α))
    if y < 0 then -q else q

/-- The same by paths: the proofs' form (`atan2Value_eq`). -/
def atan2Paths (N : ℕ) (y x : α) : α :=
  if x = 0 then (if 0 < y then (piHalfHi : α) else if y < 0 then -(piHalfHi : α) else 0)
  else
    let r := b.atanRatio N |y| |x|
    let q := if x < 0 then b.rnd ((piDouble : α) - r) else r
    if y < 0 then -q else q

end Machine

/-! ## The selects against the paths -/

/-- For doubles n and d, the code's selects compute what its former paths did. -/
theorem atanSelect_eq (b : Build) (N : ℕ) {n d : ℝ} (hn : IsDouble n) (hd : IsDouble d) :
    b.atanSelect N n d = b.atanRatio N n d := by
  have cd : ∀ t off, b.rnd (b.atanCore N t off) = b.atanCore N t off := fun _ _ => by
    unfold Machine.atanCore; exact b.rnd_eq (b.rnd_double _)
  unfold Machine.atanSelect Machine.atanRatio Machine.atanReduced
  dsimp only
  rcases lt_trichotomy n d with h | rfl | h
  · simp only [h, not_lt.2 h.le, ite_true, ite_false]
    split_ifs <;> simp [b.rnd_eq hn, b.rnd_eq hd, cd]
  · simp only [lt_irrefl, ite_false]
    split_ifs <;> simp [b.rnd_eq hn, cd]
  · simp only [h, not_lt.2 h.le, ite_true, ite_false]
    split_ifs <;> simp only [one_mul, zero_mul, sub_zero, add_zero, b.rnd_eq hn, b.rnd_eq hd] <;> congr 1 <;> ring

/-- And atan2's fma for π − r what its difference did. -/
theorem atan2Value_eq (b : Build) (N : ℕ) {y x : ℝ} (hy : IsDouble y) (hx : IsDouble x) :
    b.atan2Value N y x = b.atan2Paths N y x := by
  have rd : IsDouble (b.atanRatio N |y| |x|) := by
    unfold Machine.atanRatio Machine.atanReduced Machine.atanCore; split_ifs <;> exact b.rnd_double _
  unfold Machine.atan2Value Machine.atan2Paths
  dsimp only
  rw [atanSelect_eq b N hy.abs hx.abs]
  have e : ∀ a c : ℝ, (1 - 2 * 1) * a + c = c - a := fun a c => by ring
  split_ifs <;> simp only [mul_zero, zero_mul, sub_zero, add_zero, one_mul, b.rnd_eq rd, e]

/-! ## arctan -/

theorem abs_arctan_le (w : ℝ) : |arctan w| ≤ |w| := by
  have h : ∀ x : ℝ, 0 ≤ x → arctan x ≤ x := fun x hx => by
    have := atan_sub_atanSum 0 hx
    simp [atanSum] at this
    linarith [(abs_le.1 this).2]
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg (arctan_nonneg.2 hw), abs_of_nonneg hw]; exact h w hw
  · rw [abs_of_nonpos (arctan_le_zero.2 hw), abs_of_nonpos hw, ← arctan_neg]; exact h (-w) (by linarith)

/-- arctan moves by at most its argument's move, and by less where both have one sign. -/
theorem arctan_sub_le {a c : ℝ} (h : 0 ≤ a * c) : |arctan a - arctan c| ≤ |a - c| / (1 + a * c) := by
  have d₀ : 0 < 1 + a * c := by linarith
  have e : arctan a - arctan c = arctan ((a - c) / (1 + a * c)) := by
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add (by nlinarith)]
    congr 1; ring
  rw [e]
  refine (abs_arctan_le _).trans ?_
  rw [abs_div, abs_of_pos d₀]

theorem arctan_lip (a c : ℝ) : |arctan a - arctan c| ≤ |a - c| := by
  rcases le_or_gt 0 (a * c) with h | h
  · refine (arctan_sub_le h).trans ?_
    exact div_le_self (abs_nonneg _) (by linarith)
  · -- opposite signs: the two angles lie on either side of 0
    have key : ∀ x y : ℝ, 0 < x → y < 0 → |arctan x - arctan y| ≤ |x - y| := fun x y hx hy => by
      have a₁ := arctan_pos.2 hx
      have a₂ := arctan_lt_zero.2 hy
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      have := abs_arctan_le x; have := abs_arctan_le y
      rw [abs_of_pos a₁, abs_of_pos hx] at *
      rw [abs_of_neg a₂, abs_of_neg hy] at *
      linarith
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have hc : 0 < c := by nlinarith
      rw [abs_sub_comm, abs_sub_comm a]; exact key c a hc ha
    · rw [ha, zero_mul] at h; exact absurd h (lt_irrefl 0)
    · have hc : c < 0 := by nlinarith
      exact key a c ha hc

/-- On the fit's interval arctan is at least `atan_min` of its argument. -/
theorem arctan_ge {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ tMax) : (atanMin : ℝ) * w ≤ arctan w := by
  have s := atan_sub_atanSum 1 h₀
  simp [atanSum] at s
  have e : ((atanMin : ℚ) : ℝ) = 1 - (2681 / 10000) ^ 2 / 3 := by norm_num [atanMin, zAtan, tMax]
  have h₁' : w ≤ 2681 / 10000 := by
    have : ((tMax : ℚ) : ℝ) = 2681 / 10000 := by norm_num [tMax]
    linarith
  rw [e]
  have w2 : w ^ 2 ≤ (2681 / 10000) ^ 2 := by gcongr
  have := mul_le_mul_of_nonneg_left w2 h₀
  nlinarith [(abs_le.1 s).1]

/-! ## The constants against their values -/

theorem piHalfHi_near : |((piHalfHi : ℚ) : ℝ) - π / 2| ≤ 0.552 * U := by
  have h := pi_div_two_near
  have e : (2 : ℝ) ^ (-109 : ℤ) = 1 / 2 ^ 109 := by rw [zpow_neg, one_div]; rfl
  rw [e] at h
  rw [abs_le] at h ⊢
  push_cast at h
  rw [U_val]
  constructor <;> norm_num [piHalfLo] at h ⊢ <;> linarith [h.1, h.2]

theorem piDouble_near : |((piDouble : ℚ) : ℝ) - π| ≤ 1.104 * U := by
  have h := piHalfHi_near
  have e : ((piDouble : ℚ) : ℝ) = 2 * ((piHalfHi : ℚ) : ℝ) := by norm_num [piDouble, piHalfHi]
  rw [e, show 2 * ((piHalfHi : ℚ) : ℝ) - π = 2 * (((piHalfHi : ℚ) : ℝ) - π / 2) by ring, abs_mul, abs_two]
  linarith

theorem piSixth_near : |((piSixth : ℚ) : ℝ) - π / 6| ≤ 0.483 * U := by
  have h := pi_div_two_near
  have e : (2 : ℝ) ^ (-109 : ℤ) = 1 / 2 ^ 109 := by rw [zpow_neg, one_div]; rfl
  rw [e] at h
  rw [abs_le] at h ⊢
  push_cast at h
  rw [U_val]
  constructor <;> norm_num [piHalfLo, piHalfHi, piSixth] at h ⊢ <;> linarith [h.1, h.2]

/-- atan(inv_sqrt3) against π/6. -/
theorem invSqrt3_near : |arctan ((invSqrt3 : ℚ) : ℝ) - π / 6| ≤ 0.2266 * U := by
  set s := √3 with hs
  have s₂ : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s₀ : 0 ≤ s := Real.sqrt_nonneg 3
  have s₁ : 1.7320508 ≤ s := by nlinarith
  have π6 : arctan (s / 3) = π / 6 := by
    rw [← arctan_inv_sqrt_three, ← hs]; congr 1; field_simp; linarith
  set c := ((invSqrt3 : ℚ) : ℝ) with hc
  have cv : c = 0x1279a74590331c / 2 ^ 53 := by rw [hc]; norm_num [invSqrt3]
  have c₀ : 0.57735 ≤ c := by rw [cv]; norm_num
  have sq : |c ^ 2 - 1 / 3| ≤ 0.34791 * U := by rw [cv, U_val, abs_le]; constructor <;> norm_num
  have d : |c - s / 3| ≤ 0.3013 * U := by
    have e : c - s / 3 = (c ^ 2 - 1 / 3) / (c + s / 3) := by
      rw [eq_div_iff (by positivity)]; linear_combination (-1 / 9 : ℝ) * s₂
    have p : 0 < c + s / 3 := by linarith
    rw [e, abs_div, abs_of_pos p, div_le_iff₀ p]
    have := U_pos
    nlinarith
  rw [← π6]
  have cs : 0 ≤ c * (s / 3) := by have : 0 ≤ c := by linarith
                                  positivity
  refine (arctan_sub_le cs).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := U_pos
  have : 1.3333 ≤ 1 + c * (s / 3) := by nlinarith
  nlinarith [abs_nonneg (c - s / 3)]

theorem abs_arctan_sub_atanSum (n : ℕ) (x : ℝ) : |arctan x - atanSum n x| ≤ |x| ^ (2 * n + 1) / (2 * n + 1) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact atan_sub_atanSum n hx
  · have := atan_sub_atanSum n (x := -x) (by linarith)
    rw [arctan_neg, atanSum_neg, show -arctan x - -atanSum n x = -(arctan x - atanSum n x) by ring, abs_neg] at this
    rw [abs_of_nonpos hx]; exact this

/-- **The fit, times t, against arctan**: relatively within 1.15 times what Sollya states. -/
theorem atanFit_err {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) {t : ℝ} (ht : |t| ≤ tMax) :
    |t * evalP (atanFit N).poly (t ^ 2) - arctan t| ≤ 1.15 * ((dyadic (atanFit N).err : ℚ) : ℝ) * |arctan t| := by
  have T₁ : ((tMax : ℚ) : ℝ) = 2681 / 10000 := by norm_num [tMax]
  have ht' := ht; rw [T₁] at ht'
  have z₀ : 0 ≤ t ^ 2 := sq_nonneg t
  have z₁ : t ^ 2 ≤ ((zAtan : ℚ) : ℝ) := by rw [zAtan, Rat.cast_pow, ← sq_abs]; gcongr
  have cert := atanCertificate_holds h₁ h₂
  simp only [atanCertificate, Bool.and_eq_true] at cert
  have c₁ := nonnegOn_sound cert.1 (x := t ^ 2) (by simpa using z₀) z₁
  have c₂ := nonnegOn_sound cert.2 (x := t ^ 2) (by simpa using z₀) z₁
  simp only [evalP_addP, evalP_scaleP] at c₁ c₂
  obtain ⟨g₁, g₂, g₃, -⟩ := atanFit_facts h₁ h₂
  have g₁' : ((zAtan ^ (2 * N + 4) : ℚ) : ℝ) ≤ ((4 / 1000 * dyadic (atanFit N).err : ℚ) : ℝ) := by exact_mod_cast g₁
  have g₂' : (0 : ℝ) < (dyadic (atanFit N).err : ℚ) := by exact_mod_cast g₂
  have g₃' : ((dyadic (atanFit N).err : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by exact_mod_cast g₃
  have eT : ∀ M, atanSum M t = t * evalP (atanTaylor M) (t ^ 2) := fun M => by
    rw [atanTaylor, evalP_map_range, atanSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul]; push_cast; ring
  have tl := abs_arctan_sub_atanSum (2 * N + 4) t
  rw [eT] at tl
  have rem : |t| ^ (2 * (2 * N + 4) + 1) / (2 * ((2 * N + 4 : ℕ) : ℝ) + 1) ≤ |t| * ((zAtan ^ (2 * N + 4) : ℚ) : ℝ) := by
    have d : (1 : ℝ) ≤ 2 * ((2 * N + 4 : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    refine (div_le_self (by positivity) d).trans ?_
    rw [pow_succ, pow_mul, sq_abs, mul_comm]; push_cast
    gcongr
  push_cast at g₁' g₃' c₁ c₂ rem tl
  have tA : |t| ≤ 1.026 * |arctan t| := by
    have h := arctan_ge (w := |t|) (abs_nonneg t) ht
    have e : arctan (|t|) = |arctan t| := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
      · rw [abs_of_nonpos h, arctan_neg, abs_of_nonpos (arctan_le_zero.2 h)]
    rw [e] at h
    have : ((atanMin : ℚ) : ℝ) = 1 - (2681 / 10000) ^ 2 / 3 := by norm_num [atanMin, zAtan, tMax]
    rw [this] at h
    nlinarith [abs_nonneg t]
  set A := arctan t
  set E := ((dyadic (atanFit N).err : ℚ) : ℝ)
  set T := evalP (atanTaylor (2 * N + 4)) (t ^ 2)
  set p := evalP (atanFit N).poly (t ^ 2)
  have ET : 0 ≤ E * T := by linarith
  have T₀ : 0 ≤ T := nonneg_of_mul_nonneg_right ET g₂'
  have d : |p - T| ≤ 1.14 * E * T := by rw [abs_le]; constructor <;> linarith
  have tail : |t * T - A| ≤ |t| * (4 / 1000 * E) := by
    rw [abs_sub_comm]; refine tl.trans (rem.trans ?_); gcongr
  have tT : |t| * T ≤ |A| + |t| * (4 / 1000 * E) := by
    have : |t * T| ≤ |A| + |t * T - A| := by
      calc |t * T| = |A + (t * T - A)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_of_nonneg T₀] at this; linarith
  have t₀ := abs_nonneg t
  calc |t * p - A| = |t * (p - T) + (t * T - A)| := by congr 1; ring
    _ ≤ |t| * (1.14 * E * T) + |t| * (4 / 1000 * E) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ tail)
      rw [abs_mul]; gcongr
    _ = 1.14 * E * (|t| * T) + |t| * (4 / 1000 * E) := by ring
    _ ≤ 1.14 * E * (|A| + |t| * (4 / 1000 * E)) + |t| * (4 / 1000 * E) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg A) g₂'.le, mul_nonneg t₀ g₂'.le, mul_nonneg (mul_nonneg t₀ g₂'.le) g₂'.le]

/-! ## The polynomial in double -/

/-- t times the polynomial at the rounded t², against arctan. -/
theorem atanPoly_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) {t : ℝ} (ht : |t| ≤ tMax) :
    |t * b.horner (fun k => (((atanFit N).at k : ℚ) : ℝ)) (b.rnd (t * t)) N 0 - arctan t|
      ≤ |t| * ((atanHornerErr N : ℚ) : ℝ) + 1.15 * ((dyadic (atanFit N).err : ℚ) : ℝ) * |arctan t| := by
  have T₁ : ((tMax : ℚ) : ℝ) = 2681 / 10000 := by norm_num [tMax]
  have zv : ((zAtan : ℚ) : ℝ) = (2681 / 10000) ^ 2 := by rw [zAtan, Rat.cast_pow, T₁]
  have sq₁ : |t * t| ≤ ((zAtan : ℚ) : ℝ) := by
    rw [abs_mul, zv, ← sq]; rw [T₁] at ht; gcongr
  have sq₂ : |b.rnd (t * t) - t * t| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * ((zAtan : ℚ) : ℝ) := by
    have r := b.rnd_err (t * t)
    have := Build.η_le_U
    rw [Rat.cast_mul, u_cast]; push_cast
    rw [zv] at sq₁ ⊢; rw [U_val] at *; linarith
  obtain ⟨-, ho⟩ := horner_err b (c := fun k => (((atanFit N).at k : ℚ) : ℝ)) (a := (atanFit N).at) (e := fun _ => 0)
    (by unfold zAtan tMax; norm_num) (by unfold u; norm_num) (fun _ => le_rfl) sq₁ sq₂ N 0 (fun i _ => by simp)
  have eP := polyFrom_getD (atanFit N).poly (t * t) 0
  rw [(atanFit_facts h₁ h₂).2.2.2.2, Nat.sub_zero, List.drop_zero] at eP
  have eP' : polyFrom (fun k => (((atanFit N).at k : ℚ) : ℝ)) (t * t) N 0 = evalP (atanFit N).poly (t ^ 2) := by
    rw [sq]; exact eP
  rw [eP'] at ho
  change |b.horner _ _ N 0 - _| ≤ ((atanHornerErr N : ℚ) : ℝ) at ho
  have f := atanFit_err h₁ h₂ ht
  set h := b.horner (fun k => (((atanFit N).at k : ℚ) : ℝ)) (b.rnd (t * t)) N 0
  calc _ = |t * (h - evalP (atanFit N).poly (t ^ 2)) + (t * evalP (atanFit N).poly (t ^ 2) - arctan t)| := by
        congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul]; gcongr

/-! ## The reduction -/

theorem isDouble_q {m : ℤ} {k : ℕ} (hm : |m| < 2 ^ 53) (hk : k ≤ 1074) : IsDouble ((m / 2 ^ k : ℚ) : ℝ) :=
  ⟨m, -k, hm, by omega, by push_cast; rw [zpow_neg, zpow_natCast]; ring⟩

theorem atan_doubles : IsDouble ((invSqrt3 : ℚ) : ℝ) ∧ IsDouble ((tanPi12 : ℚ) : ℝ) ∧ IsDouble ((piSixth : ℚ) : ℝ)
    ∧ IsDouble ((piHalfHi : ℚ) : ℝ) ∧ IsDouble ((piDouble : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show invSqrt3 = ((0x1279a74590331c : ℤ) : ℚ) / 2 ^ 53 by norm_num [invSqrt3]]
    exact isDouble_q (by norm_num) (by norm_num)
  · rw [show tanPi12 = ((0x1126145e9ecd56 : ℤ) : ℚ) / 2 ^ 54 by norm_num [tanPi12]]
    exact isDouble_q (by norm_num) (by norm_num)
  · rw [show piSixth = ((0x10c152382d7366 : ℤ) : ℚ) / 2 ^ 53 by norm_num [piSixth]]
    exact isDouble_q (by norm_num) (by norm_num)
  · rw [show piHalfHi = ((0x1921fb54442d18 : ℤ) : ℚ) / 2 ^ 52 by norm_num [piHalfHi]]
    exact isDouble_q (by norm_num) (by norm_num)
  · rw [show piDouble = ((0x1921fb54442d18 : ℤ) : ℚ) / 2 ^ 51 by norm_num [piDouble]]
    exact isDouble_q (by norm_num) (by norm_num)

theorem η_tiny : η ≤ 1 / 2 ^ 1075 := by
  have : (1 : ℝ) / 2 ^ 1075 = 2 ^ (-1075 : ℤ) := by rw [zpow_neg, one_div]; rfl
  rw [this]; rfl

/-- 2^-930 and 2^-900, named, so that no tactic multiplies them out: what the least doubles add here. -/
noncomputable def tiny930 : ℝ := 1 / 2 ^ 930
noncomputable def tiny900 : ℝ := 1 / 2 ^ 900

theorem pow_le_pow' {m n : ℕ} (h : m ≤ n) : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem tiny_facts : 0 ≤ tiny930 ∧ tiny930 ≤ 1 / 10 ^ 20 ∧ η ≤ tiny930 ∧ 1000 * tiny930 ≤ tiny900 ∧ 0 ≤ tiny900
    ∧ tiny900 ≤ 1 / 10 ^ 20 := by
  have t70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 10 ^ 20 := by norm_num
  refine ⟨by unfold tiny930; positivity, (pow_le_pow' (by norm_num)).trans t70, η_tiny.trans (pow_le_pow' (by norm_num)),
    ?_, by unfold tiny900; positivity, (pow_le_pow' (by norm_num)).trans t70⟩
  unfold tiny930 tiny900
  have e : (1 : ℝ) / 2 ^ 900 = 2 ^ 30 * (1 / 2 ^ 930) := by
    rw [show (930 : ℕ) = 900 + 30 by norm_num, pow_add]; field_simp
  rw [e]; gcongr; norm_num

theorem η_small {x : ℝ} (h : 1 / 2 ^ 140 ≤ x) : η ≤ tiny930 * x := by
  have e : tiny930 * (1 / 2 ^ 140) = 1 / 2 ^ 1070 := by unfold tiny930; rw [div_mul_div_comm, one_mul, ← pow_add]
  calc η ≤ 1 / 2 ^ 1075 := η_tiny
    _ ≤ 1 / 2 ^ 1070 := pow_le_pow' (by norm_num)
    _ = tiny930 * (1 / 2 ^ 140) := e.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h tiny_facts.1

/-- What the tier's bound has past 2^-500. -/
theorem tiny_bound : 3 * tiny900 ≤ 0.001 * 2 ^ (-500 : ℤ) := by
  have h900 : tiny900 = 1 / 2 ^ 898 * (1 / 4) := by
    unfold tiny900
    rw [show (900 : ℕ) = 898 + 2 from rfl, pow_add, div_mul_div_comm, one_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have h510 : (1 : ℝ) / 2 ^ 510 = 1 / 2 ^ 10 * 2 ^ (-500 : ℤ) := by
    rw [show (2 : ℝ) ^ (-500 : ℤ) = 1 / 2 ^ 500 by rw [zpow_neg, one_div]; rfl, show (510 : ℕ) = 10 + 500 from rfl,
      pow_add, div_mul_div_comm, one_mul]
  have s : (1 : ℝ) / 2 ^ 898 ≤ 1 / 2 ^ 510 := pow_le_pow' (by norm_num)
  have p : (0 : ℝ) ≤ 2 ^ (-500 : ℤ) := by positivity
  have q : (0 : ℝ) ≤ 1 / 2 ^ 898 := by positivity
  rw [h510] at s
  rw [h900]
  set X := (1 : ℝ) / 2 ^ 898
  set Y := (2 : ℝ) ^ (-500 : ℤ)
  clear_value X Y
  have : (1 : ℝ) / 2 ^ 10 = 1 / 1024 := by norm_num
  rw [this] at s
  linarith

theorem c_bounds : 0.57735 ≤ ((invSqrt3 : ℚ) : ℝ) ∧ ((invSqrt3 : ℚ) : ℝ) ≤ 0.577351 := by
  constructor <;> norm_num [invSqrt3]

theorem T_bounds : 0.267949 ≤ ((tanPi12 : ℚ) : ℝ) ∧ ((tanPi12 : ℚ) : ℝ) ≤ 0.26795 := by
  constructor <;> norm_num [tanPi12]

theorem tMax_val : ((tMax : ℚ) : ℝ) = 2681 / 10000 := by norm_num [tMax]
theorem atanMin_val : ((atanMin : ℚ) : ℝ) = 1 - (2681 / 10000) ^ 2 / 3 := by norm_num [atanMin, zAtan, tMax]

/-- `reduced`'s test, `lo > rnd(tan_pi12·hi)`, as a bound of lo/hi either way. -/
theorem branch_test (b : Build) {lo hi : ℝ} (h₀ : 1 / 2 ^ 140 ≤ hi) :
    (b.rnd ((tanPi12 : ℚ) * hi) < lo → 0.26794 ≤ lo / hi) ∧ (¬b.rnd ((tanPi12 : ℚ) * hi) < lo → lo / hi ≤ 0.26797) := by
  have hi₀ : 0 < hi := lt_of_lt_of_le (by positivity) h₀
  obtain ⟨T₀, T₁⟩ := T_bounds
  set T := ((tanPi12 : ℚ) : ℝ)
  have tr := b.rnd_err (T * hi)
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ T), abs_of_pos hi₀] at tr
  have η₁ := η_small h₀
  obtain ⟨ε₀, ε₁, -, -, -, -⟩ := tiny_facts
  set ε : ℝ := tiny930
  have η₂ : η ≤ 1 / 10 ^ 20 * hi := η₁.trans (mul_le_mul_of_nonneg_right ε₁ hi₀.le)
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  have UT : U * (T * hi) ≤ 1 / 10 ^ 15 * hi := by
    calc U * (T * hi) ≤ 1 / 10 ^ 15 * (1 * hi) := by gcongr; linarith
      _ = _ := by ring
  have Th : 0.267949 * hi ≤ T * hi := by gcongr
  have Th' : T * hi ≤ 0.26795 * hi := by gcongr
  constructor
  · intro h
    rw [le_div_iff₀ hi₀]
    linarith [(abs_le.1 tr).1]
  · intro h
    push Not at h
    rw [div_le_iff₀ hi₀]
    linarith [(abs_le.1 tr).2]

/-- The π/6 step's quotient, from its rounded numerator and denominator. -/
theorem atanQuot_err (b : Build) {N₀ D₀ : ℝ} (hD : 1 / 2 ^ 140 ≤ D₀) (hN : |N₀| ≤ D₀) :
    |b.rnd (b.rnd N₀ / b.rnd D₀) - N₀ / D₀| ≤ 3.0005 * U * |N₀ / D₀| + 5 * tiny930 := by
  have U₀ := U_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  have D₀p : 0 < D₀ := lt_of_lt_of_le (by positivity) hD
  have ηD := η_small hD
  obtain ⟨ε₀, ε₁, ηε, εl, δ₀', δ₁'⟩ := tiny_facts
  set ε : ℝ := tiny930
  have ηD' : η ≤ 1 / 10 ^ 20 * D₀ := ηD.trans (mul_le_mul_of_nonneg_right ε₁ D₀p.le)
  have rN := b.rnd_err N₀
  have rD := b.rnd_err D₀
  rw [abs_of_pos D₀p] at rD
  set num := b.rnd N₀
  set den := b.rnd D₀
  set ts := N₀ / D₀ with hts
  have ts₁ : |ts| ≤ 1 := by rw [hts, abs_div, abs_of_pos D₀p, div_le_one D₀p]; exact hN
  have tsD : |N₀| = |ts| * D₀ := by rw [hts, abs_div, abs_of_pos D₀p]; field_simp
  have UD : U * D₀ ≤ 1 / 10 ^ 15 * D₀ := by gcongr
  have den₁ : 0.9999 * D₀ ≤ den := by linarith [(abs_le.1 rD).1]
  have den₀ : 0 < den := by linarith
  -- each part over den, as a part of D₀
  have k : ∀ X Y : ℝ, 0 ≤ Y → X ≤ Y * (0.9999 * D₀) → X / den ≤ Y := by
    intro X Y Y₀ hX
    rw [div_le_iff₀ den₀]
    exact hX.trans (by gcongr)
  have εD : 0 ≤ ε * D₀ := mul_nonneg ε₀ D₀p.le
  have Y₀ : 0 ≤ 1.0002 * U * |ts| + 1.0002 * ε := add_nonneg (by positivity) (by linarith)
  have e : (1.0002 * U * |ts| + 1.0002 * ε) * (0.9999 * D₀) = 1.00009998 * (U * (|ts| * D₀)) + 1.00009998 * (ε * D₀) := by
    ring
  have UtD : 0 ≤ U * (|ts| * D₀) := by positivity
  have a₁ : |(num - N₀) / den| ≤ 1.0002 * U * |ts| + 1.0002 * ε := by
    rw [abs_div, abs_of_pos den₀]
    refine k _ _ Y₀ ?_
    rw [tsD] at rN
    rw [e]; linarith
  have a₂ : |ts * (D₀ - den) / den| ≤ 1.0002 * U * |ts| + 1.0002 * ε := by
    rw [abs_div, abs_of_pos den₀, abs_mul, abs_sub_comm]
    refine k _ _ Y₀ ?_
    have h₁ : |ts| * |den - D₀| ≤ |ts| * (U * D₀ + η) := by gcongr
    have h₂ : |ts| * η ≤ 1 * (ε * D₀) := mul_le_mul ts₁ ηD η_pos.le (by norm_num)
    have h₃ : |ts| * (U * D₀) = U * (|ts| * D₀) := by ring
    rw [e]; nlinarith
  have q₁ : |num / den - ts| ≤ 2.0004 * U * |ts| + 3 * ε := by
    have split : num / den - ts = (num - N₀) / den + ts * (D₀ - den) / den := by
      rw [hts]; field_simp; ring
    rw [split]
    calc _ ≤ |(num - N₀) / den| + |ts * (D₀ - den) / den| := abs_add_le _ _
      _ ≤ _ := by linarith
  have rq := b.rnd_err (num / den)
  have nd : |num / den| ≤ |ts| + 2.0004 * U * |ts| + 3 * ε := by
    have := abs_sub_abs_le_abs_sub (num / den) ts; linarith
  have h₁ : U * |num / den| ≤ U * (|ts| + 2.0004 * U * |ts| + 3 * ε) := by gcongr
  have h₃ : U * (2.0004 * U * |ts|) ≤ 0.0001 * U * |ts| := by
    have : 0 ≤ U * |ts| := by positivity
    nlinarith
  have h₄ : U * (3 * ε) ≤ 3 * ε * (1 / 10 ^ 15) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left U₁ (by linarith)
  calc |b.rnd (num / den) - ts| = |(b.rnd (num / den) - num / den) + (num / den - ts)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- The π/6 step's argument (ρ − c)/(1 + ρc) for ρ from tan(π/12) to 1, and the addition formula. -/
theorem step_arg {ρ : ℝ} (ρ₀ : 0.26794 ≤ ρ) (ρ₁ : ρ ≤ 1) :
    |(ρ - ((invSqrt3 : ℚ) : ℝ)) / (1 + ρ * ((invSqrt3 : ℚ) : ℝ))| ≤ 0.26797
      ∧ arctan ((invSqrt3 : ℚ) : ℝ) + arctan ((ρ - ((invSqrt3 : ℚ) : ℝ)) / (1 + ρ * ((invSqrt3 : ℚ) : ℝ)))
        = arctan ρ := by
  obtain ⟨c₀, c₁⟩ := c_bounds
  set c := ((invSqrt3 : ℚ) : ℝ)
  have d₀ : 0 < 1 + ρ * c := by nlinarith
  have h : |(ρ - c) / (1 + ρ * c)| ≤ 0.26797 := by
    rw [abs_div, abs_of_pos d₀, div_le_iff₀ d₀, abs_le]
    constructor
    · nlinarith [mul_nonneg (by linarith : 0 ≤ ρ - 0.26794) (by linarith : 0 ≤ c)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ) (by linarith : 0 ≤ c)]
  exact ⟨h, arctan_add_step (by rw [abs_of_pos (by linarith)]; linarith) (by nlinarith) rfl (by linarith)⟩

/-- The π/6 branch of `reduced`, from its argument t near ts. -/
theorem step_branch (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) {t ts ρ : ℝ}
    (tts : |t - ts| ≤ 3.0005 * U * |ts| + 5 * tiny930) (ts₁ : |ts| ≤ 0.26797)
    (sum : arctan ((invSqrt3 : ℚ) : ℝ) + arctan ts = arctan ρ) (ρ₀ : 0 ≤ ρ) (ρ₁ : ρ ≤ 1) :
    |b.atanCore N t ((piSixth : ℚ) : ℝ) - arctan ρ|
      ≤ 1.16 * (tMax : ℝ) * (atanPolyAbs N : ℝ) + 3.02 * (tMax : ℝ) * U + 0.71 * U + (rTrig : ℝ) * U + tiny900 := by
  have U₀ := U_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  obtain ⟨ε₀, ε₁, ηε, εl, δ₀', δ₁'⟩ := tiny_facts
  set ε : ℝ := tiny930
  obtain ⟨HE₀, HE₁, -⟩ := atanRel_facts h₁ h₂
  have HE₀' : (0 : ℝ) ≤ ((atanHornerErr N : ℚ) : ℝ) := by exact_mod_cast HE₀
  obtain ⟨-, D₀, D₁, -, -⟩ := atanFit_facts h₁ h₂
  have D₀' : (0 : ℝ) < ((dyadic (atanFit N).err : ℚ) : ℝ) := by exact_mod_cast D₀
  have D₁' : ((dyadic (atanFit N).err : ℚ) : ℝ) ≤ 1 / 1000 := by
    have : ((dyadic (atanFit N).err : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by exact_mod_cast D₁
    push_cast at this; exact this
  have HE₁' : ((atanHornerErr N : ℚ) : ℝ) ≤ 1 / 10000 := by
    have : ((atanHornerErr N : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast HE₁
    push_cast at this; exact this
  have PA : ((atanPolyAbs N : ℚ) : ℝ) = ((atanHornerErr N : ℚ) : ℝ) + ((dyadic (atanFit N).err : ℚ) : ℝ) := by
    rw [atanPolyAbs]; push_cast; ring
  rw [PA, tMax_val]
  set HE := ((atanHornerErr N : ℚ) : ℝ)
  set Er := ((dyadic (atanFit N).err : ℚ) : ℝ)
  have t₁ : |t| ≤ tMax := by
    rw [tMax_val]
    have := abs_sub_abs_le_abs_sub t ts
    have : U * |ts| ≤ 1 / 10 ^ 15 * 1 := mul_le_mul U₁ (by linarith) (abs_nonneg _) (by norm_num)
    linarith
  have P := atanPoly_err b h₁ h₂ t₁
  set h := b.horner (fun k => (((atanFit N).at k : ℚ) : ℝ)) (b.rnd (t * t)) N 0
  rw [tMax_val] at t₁
  have m₁ : |t * h - arctan t| ≤ 2681 / 10000 * HE + 1.15 * Er * (2681 / 10000) := by
    refine P.trans ?_
    have : |arctan t| ≤ 2681 / 10000 := (abs_arctan_le t).trans t₁
    gcongr
  have m₂ : |arctan t - arctan ts| ≤ 3.0005 * U * 0.26797 + 5 * ε := by
    refine (arctan_lip _ _).trans (tts.trans ?_)
    have : 3.0005 * U * |ts| ≤ 3.0005 * U * 0.26797 := by gcongr
    linarith
  have m₃ : |((piSixth : ℚ) : ℝ) - arctan ((invSqrt3 : ℚ) : ℝ)| ≤ 0.483 * U + 0.2266 * U := by
    have a := piSixth_near; have c := invSqrt3_near
    calc _ = |(((piSixth : ℚ) : ℝ) - π / 6) - (arctan ((invSqrt3 : ℚ) : ℝ) - π / 6)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := add_le_add a c
  set E := 2681 / 10000 * HE + 1.15 * Er * (2681 / 10000) + (3.0005 * U * 0.26797 + 5 * ε) + (0.483 * U + 0.2266 * U)
    with hE
  have pre : |t * h + ((piSixth : ℚ) : ℝ) - arctan ρ| ≤ E := by
    rw [← sum]
    calc _ = |(t * h - arctan t) + (arctan t - arctan ts) + (((piSixth : ℚ) : ℝ) - arctan ((invSqrt3 : ℚ) : ℝ))| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ E := by linarith
  have Aπ : arctan ρ ≤ π / 4 := by rw [← arctan_one]; exact arctan_le_arctan_iff.2 ρ₁
  have A₀ : 0 ≤ arctan ρ := arctan_nonneg.2 ρ₀
  have π4 : π / 4 ≤ ((rTrig : ℚ) : ℝ) := by
    have := pi_lt_d4
    have : ((rTrig : ℚ) : ℝ) = 102944 / 131072 := by norm_num [rTrig]
    rw [this]; linarith
  have big : |t * h + ((piSixth : ℚ) : ℝ)| ≤ (rTrig : ℝ) + E := by
    have := abs_sub_abs_le_abs_sub (t * h + ((piSixth : ℚ) : ℝ)) (arctan ρ)
    rw [abs_of_nonneg A₀] at this; linarith
  have rr := b.rnd_err (t * h + ((piSixth : ℚ) : ℝ))
  have E₀ : 0 ≤ E := (abs_nonneg _).trans pre
  have UE : U * E ≤ 1 / 10 ^ 15 * E := mul_le_mul_of_nonneg_right U₁ E₀
  have Ur : U * ((rTrig : ℝ) + E) = (rTrig : ℝ) * U + U * E := by ring
  unfold Machine.atanCore
  calc _ = |(b.rnd (t * h + ((piSixth : ℚ) : ℝ)) - (t * h + ((piSixth : ℚ) : ℝ)))
        + (t * h + ((piSixth : ℚ) : ℝ) - arctan ρ)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ U * ((rTrig : ℝ) + E) + η + E := by
      have : U * |t * h + ((piSixth : ℚ) : ℝ)| ≤ U * ((rTrig : ℝ) + E) := by gcongr
      linarith
    _ ≤ _ := by rw [Ur]; rw [hE] at UE ⊢; linarith

/-- The plain branch of `reduced`: no step, t = lo/hi rounded. -/
theorem plain_branch (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) {ρ q : ℝ} (ρ₀ : 0 ≤ ρ) (ρ₁ : ρ ≤ 0.26797)
    (hq : 0 ≤ q) (hq₁ : q ≤ U) (hq' : |b.rnd ρ - ρ| ≤ q * ρ + η) :
    |b.atanCore N (b.rnd ρ) 0 - arctan ρ|
      ≤ (1.16 * (atanPolyAbs N : ℝ) / atanMin + 1.01 * U + 1.03 * q) * arctan ρ + tiny900 := by
  have U₀ := U_pos; have hη := η_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  obtain ⟨ε₀, ε₁, ηε, εl, δ₀', δ₁'⟩ := tiny_facts
  obtain ⟨HE₀, HE₁, -⟩ := atanRel_facts h₁ h₂
  have HE₀' : (0 : ℝ) ≤ ((atanHornerErr N : ℚ) : ℝ) := by exact_mod_cast HE₀
  obtain ⟨-, D₀, D₁, -, -⟩ := atanFit_facts h₁ h₂
  have D₀' : (0 : ℝ) < ((dyadic (atanFit N).err : ℚ) : ℝ) := by exact_mod_cast D₀
  have D₁' : ((dyadic (atanFit N).err : ℚ) : ℝ) ≤ 1 / 1000 := by
    have : ((dyadic (atanFit N).err : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by exact_mod_cast D₁
    push_cast at this; exact this
  have HE₁' : ((atanHornerErr N : ℚ) : ℝ) ≤ 1 / 10000 := by
    have : ((atanHornerErr N : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast HE₁
    push_cast at this; exact this
  have aM₀ : (0 : ℝ) < atanMin := by rw [atanMin_val]; norm_num
  set k : ℝ := 1 / atanMin with hk
  have k₁ : 1 ≤ k := by rw [hk, atanMin_val, le_div_iff₀ (by norm_num)]; norm_num
  have k₂ : k ≤ 1.0246 := by rw [hk, atanMin_val, div_le_iff₀ (by norm_num)]; norm_num
  have PA : 1.16 * ((atanPolyAbs N : ℚ) : ℝ) / atanMin
      = 1.16 * ((atanHornerErr N : ℚ) : ℝ) * k + 1.16 * ((dyadic (atanFit N).err : ℚ) : ℝ) * k := by
    rw [atanPolyAbs, hk]; push_cast; ring
  rw [PA]
  set HE := ((atanHornerErr N : ℚ) : ℝ)
  set Er := ((dyadic (atanFit N).err : ℚ) : ℝ)
  set ε : ℝ := tiny930
  set t := b.rnd ρ
  have t₀ : 0 ≤ t := b.rnd_nonneg ρ₀
  set A := arctan ρ
  have A₀ : 0 ≤ A := arctan_nonneg.2 ρ₀
  have ρA : ρ ≤ k * A := by
    have := arctan_ge ρ₀ (by rw [tMax_val]; linarith only [ρ₁])
    rw [hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ aM₀]; linarith
  have qρ : q * ρ ≤ U * 1 := mul_le_mul hq₁ (by linarith) ρ₀ U₀.le
  have t₁ : |t| ≤ tMax := by
    rw [abs_of_nonneg t₀, tMax_val]
    have := (abs_le.1 hq').2
    linarith
  have P := atanPoly_err b h₁ h₂ t₁
  set h := b.horner (fun k => (((atanFit N).at k : ℚ) : ℝ)) (b.rnd (t * t)) N 0
  have a₀ : 0 ≤ arctan t := arctan_nonneg.2 t₀
  rw [abs_of_nonneg t₀, abs_of_nonneg a₀] at P
  have aA : |arctan t - A| ≤ q * ρ + η := (arctan_lip _ _).trans hq'
  -- the products, each bounded linearly
  have f₁ : q * ρ ≤ 1.0246 * (q * A) := by
    calc q * ρ ≤ q * (k * A) := mul_le_mul_of_nonneg_left ρA hq
      _ = k * (q * A) := by ring
      _ ≤ 1.0246 * (q * A) := mul_le_mul_of_nonneg_right k₂ (mul_nonneg hq A₀)
  have qA : q * A ≤ 1 / 10 ^ 15 * A := (mul_le_mul_of_nonneg_right hq₁ A₀).trans (mul_le_mul_of_nonneg_right U₁ A₀)
  have qA₀ : 0 ≤ q * A := mul_nonneg hq A₀
  have tρ : t ≤ k * A + 1.0246 * (q * A) + η := by
    have := (abs_le.1 hq').2; linarith
  have f₂ : t * HE ≤ HE * (k * A) + 1.0246 / 10000 * (q * A) + η := by
    have h₁ : t * HE ≤ (k * A + 1.0246 * (q * A) + η) * HE := mul_le_mul_of_nonneg_right tρ HE₀'
    have h₂ : HE * (q * A) ≤ 1 / 10000 * (q * A) := mul_le_mul_of_nonneg_right HE₁' qA₀
    have h₃ : η * HE ≤ η * 1 := mul_le_mul_of_nonneg_left (by linarith) hη.le
    nlinarith
  have aρ : arctan t ≤ A + q * ρ + η := by have := (abs_le.1 aA).2; linarith
  have f₃ : Er * arctan t ≤ Er * (k * A) + 1 / 1000 * (q * ρ) + 1 / 1000 * η := by
    have h₁ : Er * arctan t ≤ Er * (A + q * ρ + η) := mul_le_mul_of_nonneg_left aρ D₀'.le
    have h₂ : Er * A ≤ Er * (k * A) := mul_le_mul_of_nonneg_left (by nlinarith) D₀'.le
    have h₃ : Er * (q * ρ) ≤ 1 / 1000 * (q * ρ) := mul_le_mul_of_nonneg_right D₁' (mul_nonneg hq ρ₀)
    have h₄ : Er * η ≤ 1 / 1000 * η := mul_le_mul_of_nonneg_right D₁' hη.le
    nlinarith
  have kA : k * A ≤ 1.0246 * A := mul_le_mul_of_nonneg_right k₂ A₀
  have HkA : HE * (k * A) ≤ 1 / 10000 * (1.0246 * A) := mul_le_mul HE₁' kA (by positivity) (by norm_num)
  have EkA : Er * (k * A) ≤ 1 / 1000 * (1.0246 * A) := mul_le_mul D₁' kA (by positivity) (by norm_num)
  have th : |t * h| ≤ 1.0021 * A + 3 * η := by
    have h₀ := abs_sub_abs_le_abs_sub (t * h) (arctan t)
    rw [abs_of_nonneg a₀] at h₀
    linarith only [h₀, P, aρ, f₁, qA, f₂, HkA, f₃, EkA, hη, qA₀, A₀]
  have f₄ : U * |t * h| ≤ 1.0021 * (U * A) + η := by
    have h₁ : U * |t * h| ≤ U * (1.0021 * A + 3 * η) := mul_le_mul_of_nonneg_left th U₀.le
    have h₂ : U * η ≤ 1 / 10 ^ 15 * η := mul_le_mul_of_nonneg_right U₁ hη.le
    linarith only [h₁, h₂, hη]
  have rr := b.rnd_err (t * h)
  unfold Machine.atanCore
  rw [add_zero]
  calc _ = |(b.rnd (t * h) - t * h) + (t * h - arctan t) + (arctan t - A)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (U * |t * h| + η) + (t * HE + 1.15 * Er * arctan t) + (q * ρ + η) := by
      gcongr
    _ ≤ _ := by
      have UA : 0 ≤ U * A := mul_nonneg U₀.le A₀
      have HA : 0 ≤ HE * (k * A) := by positivity
      have EA : 0 ≤ Er * (k * A) := by positivity
      have η5 : 5 * η ≤ tiny900 := by linarith
      linarith only [f₄, f₂, f₃, f₁, UA, HA, EA, qA₀, η5, hη]

/-- **`atan_k::reduced`** at 0 ≤ lo ≤ hi, hi at least 2^-140: its plain branch within a relative error, where `q` bounds
the quotient's rounding, and its π/6 branch within an absolute one. -/
theorem atanReduced_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) {lo hi q : ℝ}
    (l₀ : 0 ≤ lo) (lh : lo ≤ hi) (h₀ : 1 / 2 ^ 140 ≤ hi) (hq : 0 ≤ q) (hq₁ : q ≤ U)
    (hq' : |b.rnd (lo / hi) - lo / hi| ≤ q * (lo / hi) + η) :
    IsDouble (b.atanReduced N lo hi) ∧
      (|b.atanReduced N lo hi - arctan (lo / hi)|
          ≤ (1.16 * (atanPolyAbs N : ℝ) / atanMin + 1.01 * U + 1.03 * q) * arctan (lo / hi) + tiny900
        ∨ |b.atanReduced N lo hi - arctan (lo / hi)|
          ≤ 1.16 * (tMax : ℝ) * (atanPolyAbs N : ℝ) + 3.02 * (tMax : ℝ) * U + 0.71 * U + (rTrig : ℝ) * U
            + tiny900) := by
  have hi₀ : 0 < hi := lt_of_lt_of_le (by positivity) h₀
  refine ⟨by unfold Machine.atanReduced Machine.atanCore; split_ifs <;> exact b.rnd_double _, ?_⟩
  obtain ⟨bt₁, bt₂⟩ := branch_test b (lo := lo) h₀
  have ρ₀ : 0 ≤ lo / hi := div_nonneg l₀ hi₀.le
  have ρ₁ : lo / hi ≤ 1 := (div_le_one hi₀).2 lh
  unfold Machine.atanReduced
  split_ifs with hc
  · right
    obtain ⟨ts₁, sum⟩ := step_arg (bt₁ hc) ρ₁
    obtain ⟨c₀, c₁⟩ := c_bounds
    set c := ((invSqrt3 : ℚ) : ℝ)
    have D₁ : hi ≤ hi + c * lo := by nlinarith
    have N₁ : |lo - c * hi| ≤ hi + c * lo := by
      rw [abs_le]; constructor <;> nlinarith
    have q := atanQuot_err b (N₀ := lo - c * hi) (D₀ := hi + c * lo) (le_trans h₀ D₁) N₁
    have e : (lo - c * hi) / (hi + c * lo) = (lo / hi - c) / (1 + lo / hi * c) := by
      field_simp
    rw [e] at q
    exact step_branch b h₁ h₂ q ts₁ sum ρ₀ ρ₁
  · left
    exact plain_branch b h₁ h₂ ρ₀ (bt₂ hc) hq hq₁ hq'

theorem atanRel_eq (N : ℕ) : ((atanRel N : ℚ) : ℝ) = (atanPolyAbs N : ℝ) / atanMin + U := by
  rw [atanRel]; push_cast; rw [u_cast]

/-- `Abs` as `tMax·PolyAbs` and a number of units. -/
def atanAbsUnits : ℚ := 3 * tMax + 121 / 100 * (1 / 4) * (3 / 4) + 1 / 2 + rTrig + 1 / 2 + 111 / 100 * (1 / 2) + 15708 / 10000

theorem atanAbs_eq (N : ℕ) : ((atanAbs N : ℚ) : ℝ) = (tMax : ℝ) * (atanPolyAbs N : ℝ) + (atanAbsUnits : ℝ) * U := by
  rw [atanAbs, atanAbsUnits, ← u_cast]; push_cast; ring

theorem atanAbsUnits_val : (4.94 : ℝ) ≤ (atanAbsUnits : ℝ) ∧ (atanAbsUnits : ℝ) ≤ 4.95 := by
  constructor <;> norm_num [atanAbsUnits, tMax, rTrig]

/-- A value within κ ≤ 0.0003 of A relatively, and a little: A from the value. -/
theorem of_rel {r A κ e : ℝ} (A₀ : 0 ≤ A) (κ₁ : κ ≤ 0.0003) (h : |r - A| ≤ κ * A + e) :
    A ≤ 1.0004 * |r| + 1.0004 * e := by
  have : A ≤ |r| + |r - A| := by
    calc A = |r - (r - A)| := by rw [abs_of_nonneg (by linarith : 0 ≤ r - (r - A))]; ring
      _ ≤ _ := abs_sub _ _
  have : κ * A ≤ 0.0003 * A := mul_le_mul_of_nonneg_right κ₁ A₀
  nlinarith [abs_nonneg r]

/-- The facts of `atan_k`'s constants that `ratio` takes. -/
structure RatioFacts (N : ℕ) (P PA : ℝ) : Prop where
  P₀ : 0 ≤ P
  P₁ : P ≤ 1 / 5000
  PA₀ : 0 ≤ PA
  PA₁ : PA ≤ P
  AU : (4.94 : ℝ) ≤ (atanAbsUnits : ℝ)

/-- `ratio` without the swap, from `reduced`: the quotient's rounding goes to the absolute part, which the plain branch
does not use. -/
theorem ratio_direct {N : ℕ} {P PA q r A : ℝ} (F : RatioFacts N P PA) (hq : 0 ≤ q) (hq₁ : q ≤ U) (A₀ : 0 ≤ A)
    (A₁ : A ≤ π / 4)
    (hr : |r - A| ≤ (1.16 * P + 1.01 * U + 1.03 * q) * A + tiny900
      ∨ |r - A| ≤ 1.16 * (2681 / 10000) * PA + 3.02 * (2681 / 10000) * U + 0.71 * U + 102944 / 131072 * U + tiny900) :
    |r - A| ≤ 1.163 * (P + U) * |r| + 1.16 * ((2681 / 10000) * PA + (atanAbsUnits : ℝ) * U) + 2 * tiny900 := by
  have U₀ := U_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  have π₁ := pi_lt_d4
  have δ₀ : (0 : ℝ) ≤ tiny900 := tiny_facts.2.2.2.2.1
  have rP : 0 ≤ P * |r| := mul_nonneg F.P₀ (abs_nonneg _)
  have rU : 0 ≤ U * |r| := mul_nonneg U₀.le (abs_nonneg _)
  have AUU : 4.94 * U ≤ (atanAbsUnits : ℝ) * U := mul_le_mul_of_nonneg_right F.AU U₀.le
  have ex : 1.163 * (P + U) * |r| = 1.163 * (P * |r|) + 1.163 * (U * |r|) := by ring
  rw [ex]
  have h₀ : 0 ≤ 1.16 * ((2681 / 10000) * PA + (atanAbsUnits : ℝ) * U) := by nlinarith [F.PA₀]
  rcases hr with h | h
  · have κ₁ : 1.16 * P + 1.01 * U + 1.03 * q ≤ 0.0003 := by linarith [F.P₁]
    have κ₀ : 0 ≤ 1.16 * P + 1.01 * U := by linarith [F.P₀]
    have Ar := of_rel A₀ κ₁ h
    have h₁ : (1.16 * P + 1.01 * U) * A ≤ (1.16 * P + 1.01 * U) * (1.0004 * |r| + 1.0004 * (tiny900)) :=
      mul_le_mul_of_nonneg_left Ar κ₀
    have h₂ : (1.16 * P + 1.01 * U) * (tiny900) ≤ 0.0003 * (tiny900) :=
      mul_le_mul_of_nonneg_right (by linarith) δ₀
    have h₃ : q * A ≤ U * 0.7854 := mul_le_mul hq₁ (by linarith) A₀ U₀.le
    have ex' : (1.16 * P + 1.01 * U + 1.03 * q) * A = (1.16 * P + 1.01 * U) * A + 1.03 * (q * A) := by ring
    rw [ex'] at h
    linarith [F.PA₀]
  · have : 0 ≤ 1.163 * (P * |r|) + 1.163 * (U * |r|) := by positivity
    linarith

/-- `ratio` with the swap: π/2 − `reduced(d, n)`. -/
theorem ratio_swap (b : Build) {N : ℕ} {P PA r A' : ℝ} (F : RatioFacts N P PA) (A'₀ : 0 ≤ A')
    (A'₁ : A' ≤ π / 4)
    (hr : |r - A'| ≤ (1.16 * P + 1.01 * U + 1.03 * U) * A' + tiny900
      ∨ |r - A'| ≤ 1.16 * (2681 / 10000) * PA + 3.02 * (2681 / 10000) * U + 0.71 * U + 102944 / 131072 * U + tiny900) :
    |b.rnd ((piHalfHi : ℝ) - r) - (π / 2 - A')|
      ≤ 1.163 * (P + U) * |b.rnd ((piHalfHi : ℝ) - r)| + 1.16 * ((2681 / 10000) * PA + (atanAbsUnits : ℝ) * U)
        + 2 * tiny900 := by
  have U₀ := U_pos; have hη := η_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  obtain ⟨-, -, ηε, εl, δ₀', δ₁'⟩ := tiny_facts
  have δ₀ : (0 : ℝ) ≤ tiny900 := tiny_facts.2.2.2.2.1
  have δ₁ : tiny900 ≤ 1 / 10 ^ 20 := tiny_facts.2.2.2.2.2
  have π₁ := pi_lt_d4
  have π₀ := pi_gt_d4
  have ph := piHalfHi_near
  have PA' : P * A' ≤ P * (π / 4) := mul_le_mul_of_nonneg_left A'₁ F.P₀
  have UA' : U * A' ≤ U * (π / 4) := mul_le_mul_of_nonneg_left A'₁ U₀.le
  have PA₁ : PA ≤ 1 / 5000 := F.PA₁.trans F.P₁
  -- r against A', both branches together
  have rA : |r - A'| ≤ 1.16 * (P * A') + 1.16 * (2681 / 10000) * PA + 2.31 * U + tiny900 := by
    rcases hr with h | h
    · have : (1.16 * P + 1.01 * U + 1.03 * U) * A' = 1.16 * (P * A') + 2.04 * (U * A') := by ring
      rw [this] at h
      have : 2.04 * (U * A') ≤ 2.04 * (U * (π / 4)) := by linarith
      have : U * (π / 4) ≤ U * 0.7854 := mul_le_mul_of_nonneg_left (by linarith) U₀.le
      nlinarith [F.PA₀]
    · have : 0 ≤ P * A' := mul_nonneg F.P₀ A'₀
      linarith
  have small : 1.16 * (P * A') + 1.16 * (2681 / 10000) * PA + 2.31 * U + tiny900 ≤ 0.00025 := by
    have : P * (π / 4) ≤ 1 / 5000 * 0.7854 := mul_le_mul F.P₁ (by linarith) (by linarith) (by norm_num)
    linarith
  have rpos : |(piHalfHi : ℝ) - r| ≤ 1.5711 := by
    rw [abs_le] at ph rA ⊢; constructor <;> linarith
  have rr := b.rnd_err ((piHalfHi : ℝ) - r)
  set v := b.rnd ((piHalfHi : ℝ) - r)
  have Uv : U * |(piHalfHi : ℝ) - r| ≤ 1.5711 * U := by
    have := mul_le_mul_of_nonneg_left rpos U₀.le; linarith
  have vθ : |v - (π / 2 - A')| ≤ U * |(piHalfHi : ℝ) - r| + η + 0.552 * U + |r - A'| := by
    calc |v - (π / 2 - A')| = |(v - ((piHalfHi : ℝ) - r)) + (((piHalfHi : ℝ) - π / 2)) + (A' - r)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by rw [abs_sub_comm A' r]; linarith
  have vθ' : |v - (π / 2 - A')| ≤ 1.16 * (P * A') + 1.16 * (2681 / 10000) * PA + 4.434 * U + 2 * tiny900 := by
    linarith
  -- v is past π/4 − 0.0003, so A' ≤ 1.0004·|v|
  have Av : A' ≤ 1.0004 * |v| := by
    have := abs_sub_abs_le_abs_sub (π / 2 - A') v
    rw [abs_of_nonneg (by linarith), abs_sub_comm] at this
    linarith
  have PAv : P * A' ≤ P * (1.0004 * |v|) := mul_le_mul_of_nonneg_left Av F.P₀
  have rP : 0 ≤ P * |v| := mul_nonneg F.P₀ (abs_nonneg _)
  have rU : 0 ≤ U * |v| := mul_nonneg U₀.le (abs_nonneg _)
  have AUU : 4.94 * U ≤ (atanAbsUnits : ℝ) * U := mul_le_mul_of_nonneg_right F.AU U₀.le
  have ex : 1.163 * (P + U) * |v| = 1.163 * (P * |v|) + 1.163 * (U * |v|) := by ring
  rw [ex]
  nlinarith

theorem ratioFacts (N : ℕ) (h₁ : 2 ≤ N) (h₂ : N ≤ 11) :
    RatioFacts N ((atanPolyAbs N : ℝ) / atanMin) (atanPolyAbs N : ℝ) := by
  have aM₀ : (0 : ℝ) < atanMin := by rw [atanMin_val]; norm_num
  have aM₁ : (atanMin : ℝ) ≤ 1 := by rw [atanMin_val]; norm_num
  obtain ⟨HE₀, -, R₁⟩ := atanRel_facts h₁ h₂
  obtain ⟨-, D₀, -, -, -⟩ := atanFit_facts h₁ h₂
  have PA₀ : (0 : ℝ) ≤ (atanPolyAbs N : ℝ) := by
    have : (0 : ℚ) ≤ atanPolyAbs N := by unfold atanPolyAbs; positivity
    exact_mod_cast this
  have R₁' : (atanRel N : ℝ) ≤ 1 / 5000 := by
    have : ((atanRel N : ℚ) : ℝ) ≤ ((1 / 5000 : ℚ) : ℝ) := by exact_mod_cast R₁
    push_cast at this; exact this
  rw [atanRel_eq] at R₁'
  refine ⟨div_nonneg PA₀ aM₀.le, by linarith [U_pos], PA₀, ?_, atanAbsUnits_val.1⟩
  rw [le_div_iff₀ aM₀]; nlinarith

/-- **`atan_k::ratio`** at n, d ≥ 0, the larger at least 2^-140: the angle of (d, n), within `Rel` and `Abs` of
`atan_k`, for any rounding of n/d within `q ≤ U` where n ≤ d. -/
theorem atanRatio_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) {n d q : ℝ} (n₀ : 0 ≤ n) (d₀ : 0 ≤ d)
    (big : 1 / 2 ^ 140 ≤ max n d) (hq : 0 ≤ q) (hq₁ : q ≤ U)
    (hq' : n ≤ d → |b.rnd (n / d) - n / d| ≤ q * (n / d) + η) :
    IsDouble (b.atanRatio N n d) ∧ |b.atanRatio N n d - atan2R n d|
      ≤ 1.163 * (atanRel N : ℝ) * |b.atanRatio N n d| + 1.16 * (atanAbs N : ℝ) + 2 * tiny900 := by
  have F := ratioFacts N h₁ h₂
  have U₀ := U_pos
  rw [atanRel_eq, atanAbs_eq, tMax_val]
  have conv : ∀ X Y qq : ℝ, (|X - Y| ≤ (1.16 * (atanPolyAbs N : ℝ) / atanMin + 1.01 * U + 1.03 * qq) * Y + tiny900
        ∨ |X - Y| ≤ 1.16 * (tMax : ℝ) * (atanPolyAbs N : ℝ) + 3.02 * (tMax : ℝ) * U + 0.71 * U + (rTrig : ℝ) * U
          + tiny900) →
      (|X - Y| ≤ (1.16 * ((atanPolyAbs N : ℝ) / atanMin) + 1.01 * U + 1.03 * qq) * Y + tiny900
        ∨ |X - Y| ≤ 1.16 * (2681 / 10000) * (atanPolyAbs N : ℝ) + 3.02 * (2681 / 10000) * U + 0.71 * U
          + 102944 / 131072 * U + tiny900) := by
    intro X Y qq h
    have rT : ((rTrig : ℚ) : ℝ) = 102944 / 131072 := by norm_num [rTrig]
    rw [tMax_val, rT, mul_div_assoc] at h
    exact h
  unfold Machine.atanRatio
  split_ifs with hdn
  · have n₁ : 1 / 2 ^ 140 ≤ n := by rwa [max_eq_left hdn.le] at big
    have n₀' : 0 < n := lt_of_lt_of_le (by positivity) n₁
    have rq : |b.rnd (d / n) - d / n| ≤ U * (d / n) + η := by
      have := b.rnd_err (d / n); rwa [abs_of_nonneg (div_nonneg d₀ n₀'.le)] at this
    obtain ⟨-, hr⟩ := atanReduced_err b h₁ h₂ d₀ hdn.le n₁ U₀.le le_rfl rq
    have hr' := conv _ _ _ hr
    have A'₀ : 0 ≤ arctan (d / n) := arctan_nonneg.2 (div_nonneg d₀ n₀'.le)
    have A'₁ : arctan (d / n) ≤ π / 4 := by
      rw [← arctan_one]; exact arctan_le_arctan_iff.2 ((div_le_one n₀').2 hdn.le)
    refine ⟨b.rnd_double _, ?_⟩
    rw [atan2R_swap _ _ n₀'.ne', ite_eq_right (by linarith)]
    exact ratio_swap b F A'₀ A'₁ hr'
  · have dn : n ≤ d := not_lt.1 hdn
    have d₁ : 1 / 2 ^ 140 ≤ d := by rwa [max_eq_right dn] at big
    have d₀' : 0 < d := lt_of_lt_of_le (by positivity) d₁
    obtain ⟨rd, hr⟩ := atanReduced_err b h₁ h₂ n₀ dn d₁ hq hq₁ (hq' dn)
    refine ⟨rd, ?_⟩
    rw [atan2R, ite_eq_left d₀']
    have A₁ : arctan (n / d) ≤ π / 4 := by
      rw [← arctan_one]; exact arctan_le_arctan_iff.2 ((div_le_one d₀').2 dn)
    exact ratio_direct F hq hq₁ (arctan_nonneg.2 (div_nonneg n₀ d₀'.le)) A₁ (conv _ _ _ hr)

/-! ## The attempts -/

/-- The size of `atan_k` at the output's target, and its constants (`Rel`, `Abs`, `Atan2Rel`, `Atan2Abs`). -/
structure AtanSize where
  N : ℕ
  Rel : ℝ
  Abs : ℝ
  Atan2Rel : ℝ
  Atan2Abs : ℝ
  h₁ : 2 ≤ N
  h₂ : N ≤ 11
  hRel : ((atanRel N : ℚ) : ℝ) ≤ 1.001 * Rel
  hAbs : ((atanAbs N : ℚ) : ℝ) ≤ 1.001 * Abs
  hRel2 : ((atanRel N : ℚ) : ℝ) + U ≤ 1.001 * Atan2Rel
  hAbs2 : ((atanAbs N : ℚ) : ℝ) + 1.61 * U ≤ 1.001 * Atan2Abs
  hTop : Rel ≤ 1 / 100 ∧ Atan2Rel ≤ 1 / 100

noncomputable def atanFpValue (b : Build) (size : AtanSize) (x : ℚ) (rd : Reading) : ℝ := b.atanValue size.N (rd.double b x)
noncomputable def atanFpBound (b : Build) (size : AtanSize) (x : ℚ) (rd : Reading) : ℝ :=
  b.fpInputBound rd (b.logAbsBound size.Rel size.Abs |atanFpValue b size x rd|) (rd.double b x) 1

theorem atanAbs_ge (N : ℕ) (h₁ : 2 ≤ N) (h₂ : N ≤ 11) : 4.94 * U ≤ ((atanAbs N : ℚ) : ℝ) := by
  rw [atanAbs_eq]
  have := (ratioFacts N h₁ h₂).PA₀
  have := atanAbsUnits_val.1
  have : (4.94 : ℝ) * U ≤ (atanAbsUnits : ℝ) * U := mul_le_mul_of_nonneg_right this U_pos.le
  have : (0 : ℝ) ≤ (tMax : ℝ) * (atanPolyAbs N : ℝ) := by rw [tMax_val]; positivity
  linarith

theorem atanRel_nonneg (N : ℕ) (h₁ : 2 ≤ N) (h₂ : N ≤ 11) : 0 ≤ ((atanRel N : ℚ) : ℝ) := by
  rw [atanRel_eq]; have := (ratioFacts N h₁ h₂).P₀; linarith [U_pos]

/-- **atan on the double tier.** -/
theorem atan_result (b : Build) (size : AtanSize) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) :
    KernelResult (atanFpValue b size x rd) (atanFpBound b size x rd) (arctan x) := by
  have U₀ := U_pos; have hη := η_pos
  obtain ⟨Xd, near, r₀, r₁⟩ := reading_near b hrd
  set X := rd.double b x
  have R := atanRatio_err b size.h₁ size.h₂ (n := |X|) (d := 1) (q := 0) (abs_nonneg X) zero_le_one
    (by rw [show (1 : ℝ) / 2 ^ 140 = 1 / 2 ^ 140 by rfl]; exact le_trans (by norm_num) (le_max_right _ _)) le_rfl U₀.le
    (fun _ => by rw [div_one, b.rnd_eq Xd.abs, sub_self, abs_zero, zero_mul, zero_add]; exact hη.le)
  obtain ⟨rD, rE⟩ := R
  set m := b.atanRatio size.N |X| 1
  have θ : atan2R |X| 1 = arctan (|X|) := by rw [atan2R, ite_eq_left one_pos, div_one]
  rw [θ] at rE
  obtain ⟨se, sa⟩ := signed_err arctan_neg X m
  have vE : atanFpValue b size x rd = Machine.signed X m := by
    unfold atanFpValue Machine.atanValue
    rw [atanSelect_eq b size.N Xd.abs (by simpa using isDouble_int (n := 1) (by norm_num))]
  have R₀ := atanRel_nonneg size.N size.h₁ size.h₂
  have A₁ := atanAbs_ge size.N size.h₁ size.h₂
  have hR := size.hRel; have hA := size.hAbs; have hT := size.hTop.1
  have Rp : 0 ≤ size.Rel := by linarith
  have Ap : U ≤ size.Abs := by linarith
  obtain ⟨B₁, B₂⟩ := logAbsBound_ge b Rp hT Ap (v := |Machine.signed X m|) (by rw [abs_abs]; linarith [U_pos])
  have tη : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e9 : 2 * tiny900 ≤ 0.001 * 2 ^ (-500 : ℤ) := by
    have := tiny_bound; have := tiny_facts.2.2.2.2.1; linarith
  set B := b.logAbsBound size.Rel size.Abs |Machine.signed X m|
  have mv : |m| = |Machine.signed X m| := sa.symm
  have close : |Machine.signed X m - arctan (X : ℝ)| ≤ 1.187 * B := by
    rw [se]
    refine rE.trans ?_
    rw [mv]
    have s₁ : 1.163 * ((atanRel size.N : ℚ) : ℝ) * |Machine.signed X m| ≤ 1.163 * (1.001 * size.Rel) * |Machine.signed X m| := by
      gcongr
    have s₂ : 0 ≤ size.Rel * |Machine.signed X m| := by positivity
    have s₃ : 0 ≤ size.Abs := by linarith
    linarith
  have Um : U * |Machine.signed X m| ≤ B := by
    -- |v| ≤ π/2 + a little, and B is past four units
    have mb : |m| ≤ 1.58 := by
      have F := ratioFacts size.N size.h₁ size.h₂
      have h₀ := abs_sub_abs_le_abs_sub m (arctan (|X|))
      have a₁ : |arctan (|X|)| ≤ π / 2 := le_of_lt (by
        rw [abs_lt]; exact ⟨by linarith [neg_pi_div_two_lt_arctan (|X|)], arctan_lt_pi_div_two _⟩)
      have Rr : ((atanRel size.N : ℚ) : ℝ) ≤ 0.0003 := by
        rw [atanRel_eq]; have := F.P₁; rw [U_val]; linarith
      have h₁ : 1.163 * ((atanRel size.N : ℚ) : ℝ) * |m| ≤ 1.163 * 0.0003 * |m| := by gcongr
      have h₂ : ((atanAbs size.N : ℚ) : ℝ) ≤ 0.001 := by
        rw [atanAbs_eq, tMax_val]
        have : (atanAbsUnits : ℝ) * U ≤ 4.95 * U := mul_le_mul_of_nonneg_right atanAbsUnits_val.2 U₀.le
        have := F.PA₁; have := F.P₁
        rw [U_val] at *; linarith
      have h₃ : 2 * tiny900 ≤ 0.001 := le_trans e9 (by
        have : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        linarith)
      have := pi_lt_d4
      linarith only [h₀, a₁, rE, h₁, h₂, h₃, this, abs_nonneg m]
    rw [← mv]
    have : U * |m| ≤ U * 1.58 := mul_le_mul_of_nonneg_left mb U₀.le
    have : 0 ≤ size.Rel * |Machine.signed X m| := by positivity
    linarith
  rw [vE]
  unfold atanFpBound
  rw [vE]
  refine fp_result b (f := arctan) hrd (signed_double rD) (b.rnd_double _) B₁ Um zero_le_one
    (by rw [mul_one]; linarith) (by linarith) (fun n => ?_)
  have p : 0 ≤ 1 / 2 ^ 50 * |X| := by positivity
  have B₀ : 0 ≤ B := le_trans (by positivity) B₁
  refine (arctan_lip _ _).trans (n.trans ?_)
  rw [mul_one]; linarith

/-! ## atan2 -/

theorem atan2R_quadrant (Y X : ℝ) (hX : X ≠ 0) :
    atan2R Y X = (if Y < 0 then -1 else 1) * (if X < 0 then π - arctan (|Y| / |X|) else arctan (|Y| / |X|)) := by
  unfold atan2R
  rcases lt_or_gt_of_ne hX with hx | hx <;> rcases lt_or_ge Y 0 with hy | hy
  · rw [ite_eq_right (by linarith), ite_eq_left hx, ite_eq_right (by linarith), ite_eq_left hy, ite_eq_left hx,
      abs_of_neg hy, abs_of_neg hx, neg_div_neg_eq]
    ring
  · rw [ite_eq_right (by linarith), ite_eq_left hx, ite_eq_left hy, ite_eq_right (by linarith), ite_eq_left hx,
      abs_of_nonneg hy, abs_of_neg hx, div_neg, arctan_neg]
    ring
  · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_right (by linarith), abs_of_neg hy, abs_of_pos hx, neg_div, arctan_neg]
    ring
  · rw [ite_eq_left hx, ite_eq_right (by linarith), ite_eq_right (by linarith), abs_of_nonneg hy, abs_of_pos hx]
    ring

theorem atan2R_abs_le (y x : ℝ) : |atan2R y x| ≤ π := by
  have a := neg_pi_div_two_lt_arctan (y / x); have c := arctan_lt_pi_div_two (y / x); have := pi_pos
  unfold atan2R
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · rw [abs_le]; constructor <;> linarith
  · have : arctan (y / x) ≤ 0 := arctan_le_zero.2 (div_nonpos_of_nonneg_of_nonpos h₃ h₂.le)
    rw [abs_le]; constructor <;> linarith
  · have : 0 ≤ arctan (y / x) := arctan_nonneg.2 (div_nonneg_of_nonpos (by linarith) h₂.le)
    rw [abs_le]; constructor <;> linarith
  all_goals rw [abs_le]; constructor <;> linarith

/-- **atan2's kernel** at doubles Y and X, X 0 or past 2^-65. -/
theorem atan2_kernel (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) {Y X : ℝ} (X₀ : X = 0 ∨ 1 / 2 ^ 65 ≤ |X|)
    (Yd : IsDouble Y) (Xd : IsDouble X) :
    |b.atan2Value N Y X - atan2R Y X|
      ≤ 1.17 * ((((atanRel N : ℚ) : ℝ) + U) * |b.atan2Value N Y X| + ((atanAbs N : ℚ) : ℝ) + 1.61 * U) + 3 * tiny900 := by
  have U₀ := U_pos; have hη := η_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  obtain ⟨-, -, ηε, εl, δ₀', δ₁'⟩ := tiny_facts
  have R₀ := atanRel_nonneg N h₁ h₂
  have A₁ := atanAbs_ge N h₁ h₂
  have F := ratioFacts N h₁ h₂
  have Rr : ((atanRel N : ℚ) : ℝ) ≤ 0.0003 := by rw [atanRel_eq]; have := F.P₁; rw [U_val]; linarith
  have Aa : ((atanAbs N : ℚ) : ℝ) ≤ 0.001 := by
    rw [atanAbs_eq, tMax_val]
    have : (atanAbsUnits : ℝ) * U ≤ 4.95 * U := mul_le_mul_of_nonneg_right atanAbsUnits_val.2 U₀.le
    have := F.PA₁; have := F.P₁
    rw [U_val] at *; linarith
  have δ₀ : (0 : ℝ) ≤ tiny900 := tiny_facts.2.2.2.2.1
  have base : ∀ w : ℝ, 1.17 * ((atanAbs N : ℚ) : ℝ) ≤ 1.17 * ((((atanRel N : ℚ) : ℝ) + U) * |w| + ((atanAbs N : ℚ) : ℝ) + 1.61 * U)
      := fun w => by
    have : 0 ≤ (((atanRel N : ℚ) : ℝ) + U) * |w| := mul_nonneg (by linarith) (abs_nonneg w)
    linarith
  have ph := piHalfHi_near
  have pd := piDouble_near
  have π₁ := pi_lt_d4; have π₀ := pi_gt_d4
  rw [atan2Value_eq b N Yd Xd]
  unfold Machine.atan2Paths
  by_cases hx : X = 0
  · -- x = 0: ±π/2 or 0
    rw [ite_eq_left hx]
    subst hx
    have half : 0.552 * U ≤ 1.17 * ((atanAbs N : ℚ) : ℝ) := by linarith
    unfold atan2R
    rw [ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0)]
    by_cases h₃ : 0 < Y
    · simp only [h₃, ite_true]
      have := base ((piHalfHi : ℚ) : ℝ)
      linarith
    · by_cases h₄ : Y < 0
      · simp only [h₃, h₄, ite_true, ite_false]
        have := base (-((piHalfHi : ℚ) : ℝ))
        rw [show -((piHalfHi : ℚ) : ℝ) - -(π / 2) = -(((piHalfHi : ℚ) : ℝ) - π / 2) by ring, abs_neg]
        linarith
      · simp only [h₃, h₄, ite_false, sub_self, abs_zero]
        have := base 0
        linarith
  · rw [ite_eq_right hx]
    dsimp only
    have X₁ : 1 / 2 ^ 65 ≤ |X| := X₀.resolve_left hx
    have Xp : 0 < |X| := abs_pos.2 hx
    have big : 1 / 2 ^ 140 ≤ max |Y| |X| := le_trans (le_trans (by gcongr <;> norm_num) X₁) (le_max_right _ _)
    have rq : |Y| ≤ |X| → |b.rnd (|Y| / |X|) - |Y| / (|X|)| ≤ U * (|Y| / |X|) + η := fun _ => by
      have := b.rnd_err (|Y| / |X|); rwa [abs_of_nonneg (div_nonneg (abs_nonneg Y) Xp.le)] at this
    obtain ⟨-, rE⟩ := atanRatio_err b h₁ h₂ (abs_nonneg Y) (abs_nonneg X) big U₀.le le_rfl rq
    set r := b.atanRatio N |Y| |X|
    have φ : atan2R |Y| |X| = arctan (|Y| / |X|) := by rw [atan2R, ite_eq_left Xp]
    rw [φ] at rE
    set A := arctan (|Y| / |X|)
    have A₀ : 0 ≤ A := arctan_nonneg.2 (div_nonneg (abs_nonneg Y) Xp.le)
    have A₁' : A < π / 2 := arctan_lt_pi_div_two _
    rw [atan2R_quadrant Y X hx]
    have rA : |r - A| ≤ 1.163 * 0.0003 * |r| + 0.00117 + 2 * (tiny900) := by
      have : 1.163 * ((atanRel N : ℚ) : ℝ) * |r| ≤ 1.163 * 0.0003 * |r| := by gcongr
      linarith
    have δ₁ : tiny900 ≤ 1 / 10 ^ 20 := tiny_facts.2.2.2.2.2
    have key : ∀ q T : ℝ, |(if Y < 0 then -q else q) - (if Y < 0 then -1 else 1) * T| = |q - T|
        ∧ |(if Y < 0 then -q else q)| = |q| := fun q T => by
      by_cases h : Y < 0
      · rw [ite_eq_left h, ite_eq_left h]
        exact ⟨by rw [show -q - -1 * T = -(q - T) by ring, abs_neg], abs_neg q⟩
      · rw [ite_eq_right h, ite_eq_right h, one_mul]; exact ⟨rfl, rfl⟩
    have rE' : |r - A| ≤ 1.163 * ((atanRel N : ℚ) : ℝ) * |r| + 1.16 * ((atanAbs N : ℚ) : ℝ) + 2 * (tiny900) := by
      linarith
    by_cases hxn : X < 0
    · -- x < 0: π − r
      simp only [hxn, ite_true]
      obtain ⟨k₁, k₂⟩ := key (b.rnd (((piDouble : ℚ) : ℝ) - r)) (π - A)
      rw [k₁, k₂]
      have rr := b.rnd_err (((piDouble : ℚ) : ℝ) - r)
      set v := b.rnd (((piDouble : ℚ) : ℝ) - r)
      have e₁ : |v - (π - A)| ≤ U * |((piDouble : ℚ) : ℝ) - r| + η + 1.104 * U + |r - A| := by
        calc |v - (π - A)| = |(v - (((piDouble : ℚ) : ℝ) - r)) + (((piDouble : ℚ) : ℝ) - π) + (A - r)| := by
              congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ _ := by rw [abs_sub_comm A r]; linarith
      have rb : |r| ≤ 1.573 := by
        have := abs_sub_abs_le_abs_sub r A
        rw [abs_of_nonneg A₀] at this
        linarith
      have pr : |((piDouble : ℚ) : ℝ) - r| ≤ 3.15 := by
        have := abs_le.1 pd
        rw [abs_le]; constructor <;> linarith [abs_le.1 rA, abs_nonneg r, le_abs_self r, neg_abs_le r]
      have Upr : U * |((piDouble : ℚ) : ℝ) - r| ≤ U * 3.15 := mul_le_mul_of_nonneg_left pr U₀.le
      have hv : π - A - |v - (π - A)| ≤ |v| := by
        have h₀ := abs_sub_abs_le_abs_sub (π - A) v
        rw [abs_of_nonneg (by linarith), abs_sub_comm] at h₀
        linarith
      have vbig : 1.56 ≤ |v| := by linarith [abs_le.1 rA]
      have pv : |((piDouble : ℚ) : ℝ) - r| ≤ 1.0001 * |v| := by
        have h₀ := abs_sub_abs_le_abs_sub (((piDouble : ℚ) : ℝ) - r) v
        rw [abs_sub_comm (((piDouble : ℚ) : ℝ) - r) v] at h₀
        linarith
      have rv : |r| ≤ 1.003 * |v| := by
        have h₀ := abs_sub_abs_le_abs_sub r A
        rw [abs_of_nonneg A₀] at h₀
        linarith [abs_le.1 rA]
      have h₃ : 1.163 * ((atanRel N : ℚ) : ℝ) * |r| ≤ 1.163 * ((atanRel N : ℚ) : ℝ) * (1.003 * |v|) := by gcongr
      have h₄ : U * |((piDouble : ℚ) : ℝ) - r| ≤ U * (1.0001 * |v|) := mul_le_mul_of_nonneg_left pv U₀.le
      have h₅ : 0 ≤ ((atanRel N : ℚ) : ℝ) * |v| := by positivity
      have h₆ : 0 ≤ U * |v| := by positivity
      have ex : 1.17 * ((((atanRel N : ℚ) : ℝ) + U) * |v| + ((atanAbs N : ℚ) : ℝ) + 1.61 * U)
          = 1.17 * (((atanRel N : ℚ) : ℝ) * |v|) + 1.17 * (U * |v|) + 1.17 * ((atanAbs N : ℚ) : ℝ) + 1.17 * 1.61 * U := by ring
      rw [ex]
      linarith
    · -- x > 0: r itself
      simp only [hxn, ite_false]
      obtain ⟨k₁, k₂⟩ := key r A
      rw [k₁, k₂]
      have h₅ : 0 ≤ ((atanRel N : ℚ) : ℝ) * |r| := by positivity
      have h₆ : 0 ≤ U * |r| := by positivity
      have ex : 1.17 * ((((atanRel N : ℚ) : ℝ) + U) * |r| + ((atanAbs N : ℚ) : ℝ) + 1.61 * U)
          = 1.17 * (((atanRel N : ℚ) : ℝ) * |r|) + 1.17 * (U * |r|) + 1.17 * ((atanAbs N : ℚ) : ℝ) + 1.17 * 1.61 * U := by ring
      rw [ex]
      linarith

theorem atanRatio_double (b : Build) (N : ℕ) (n d : ℝ) : IsDouble (b.atanRatio N n d) := by
  unfold Machine.atanRatio Machine.atanReduced Machine.atanCore; split_ifs <;> exact b.rnd_double _

theorem atan2Value_double (b : Build) (N : ℕ) (Y X : ℝ) : IsDouble (b.atan2Value N Y X) := by
  obtain ⟨-, -, -, hD, -⟩ := atan_doubles
  unfold Machine.atan2Value
  dsimp only
  split_ifs <;> first | exact hD | exact hD.neg | exact isDouble_zero | exact (b.rnd_double _).neg | exact b.rnd_double _

/-- A coordinate known within a relative α < 1 keeps its sign. -/
theorem sign_kept {Y y α : ℝ} (h : |Y - y| ≤ α * |Y|) (α₁ : α < 1) :
    (Y = 0 ↔ y = 0) ∧ (Y < 0 ↔ y < 0) ∧ (0 < Y ↔ 0 < y) := by
  have a := abs_le.1 h
  rcases lt_trichotomy Y 0 with hY | hY | hY
  · rw [abs_of_neg hY] at a
    have : y < 0 := by nlinarith [a.1, a.2]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => this, fun _ => hY⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · subst hY
    simp at a
    have : y = 0 := by linarith [a.1, a.2]
    subst this; simp
  · rw [abs_of_pos hY] at a
    have : 0 < y := by nlinarith [a.1, a.2]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun _ => this, fun _ => hY⟩⟩

/-- **The angle's move** under relative roundings of both coordinates: at most half of their sum, and a hair. -/
theorem atan2_move {Y y X x α β : ℝ} (hy : |Y - y| ≤ α * |Y|) (hx : |X - x| ≤ β * |X|) (α₀ : 0 ≤ α)
    (α₁ : α ≤ 1 / 2 ^ 50) (β₀ : 0 ≤ β) (β₁ : β ≤ 1 / 2 ^ 50) : |atan2R Y X - atan2R y x| ≤ 0.51 * (α + β) := by
  have αl : α < 1 := lt_of_le_of_lt α₁ (by norm_num)
  have βl : β < 1 := lt_of_le_of_lt β₁ (by norm_num)
  obtain ⟨y₀, y₁, y₂⟩ := sign_kept hy αl
  obtain ⟨x₀, x₁, x₂⟩ := sign_kept hx βl
  have r₀ : 0 ≤ 0.51 * (α + β) := by positivity
  by_cases hX : X = 0
  · have hx' : x = 0 := x₀.1 hX
    subst hX hx'
    unfold atan2R
    simp only [lt_irrefl, ite_false]
    by_cases h₁ : 0 < Y
    · simp [h₁, y₂.1 h₁]
      exact r₀
    · have h₁' : ¬0 < y := fun h => h₁ (y₂.2 h)
      by_cases h₂ : Y < 0
      · simp [h₁, h₁', h₂, y₁.1 h₂]; exact r₀
      · have h₂' : ¬y < 0 := fun h => h₂ (y₁.2 h)
        simp [h₁, h₁', h₂, h₂']; exact r₀
  · have hx' : x ≠ 0 := fun h => hX (x₀.2 h)
    rw [atan2R_quadrant Y X hX, atan2R_quadrant y x hx']
    -- the same quadrant: the angles differ by that of |Y|/|X| against |y|/|x|
    have key : |(if Y < 0 then (-1 : ℝ) else 1) * (if X < 0 then π - arctan (|Y| / |X|) else arctan (|Y| / |X|))
        - (if y < 0 then -1 else 1) * (if x < 0 then π - arctan (|y| / |x|) else arctan (|y| / |x|))|
        = |arctan (|Y| / |X|) - arctan (|y| / |x|)| := by
      by_cases h₁ : Y < 0 <;> by_cases h₂ : X < 0
      · rw [ite_eq_left h₁, ite_eq_left (y₁.1 h₁), ite_eq_left h₂, ite_eq_left (x₁.1 h₂)]; congr 1; ring
      · rw [ite_eq_left h₁, ite_eq_left (y₁.1 h₁), ite_eq_right h₂, ite_eq_right (fun h => h₂ (x₁.2 h)), ← abs_neg]
        congr 1; ring
      · rw [ite_eq_right h₁, ite_eq_right (fun h => h₁ (y₁.2 h)), ite_eq_left h₂, ite_eq_left (x₁.1 h₂), ← abs_neg]
        congr 1; ring
      · rw [ite_eq_right h₁, ite_eq_right (fun h => h₁ (y₁.2 h)), ite_eq_right h₂, ite_eq_right (fun h => h₂ (x₁.2 h))]
        congr 1; ring
    rw [key]
    set p := |X|; set p' := |x|; set q := |Y|; set q' := |y|
    have p₀ : 0 < p := abs_pos.2 hX
    have p₀' : 0 < p' := abs_pos.2 hx'
    have q₀ : 0 ≤ q := abs_nonneg Y
    have q₀' : 0 ≤ q' := abs_nonneg y
    have dp : |p - p'| ≤ β * p := (abs_abs_sub_abs_le_abs_sub X x).trans hx
    have dq : |q - q'| ≤ α * q := (abs_abs_sub_abs_le_abs_sub Y y).trans hy
    have ww : 0 ≤ q / p * (q' / p') := by positivity
    refine (arctan_sub_le ww).trans ?_
    have e : |q / p - q' / p'| / (1 + q / p * (q' / p')) = |q * p' - q' * p| / (p * p' + q * q') := by
      have : 0 < p * p' + q * q' := by positivity
      rw [div_sub_div _ _ p₀.ne' p₀'.ne', abs_div, abs_of_pos (by positivity : 0 < p * p'),
        show 1 + q / p * (q' / p') = (p * p' + q * q') / (p * p') by field_simp]
      field_simp
    rw [e]
    have num : |q * p' - q' * p| ≤ (α + β) * (p * q) := by
      have : q * p' - q' * p = q * (p' - p) + p * (q - q') := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg q₀, abs_of_pos p₀, abs_sub_comm p' p]
      have : q * |p - p'| ≤ q * (β * p) := mul_le_mul_of_nonneg_left dp q₀
      have : p * |q - q'| ≤ p * (α * q) := mul_le_mul_of_nonneg_left dq p₀.le
      nlinarith
    have den : 0.99 * (p ^ 2 + q ^ 2) ≤ p * p' + q * q' := by
      have h₁ : p * (p - β * p) ≤ p * p' := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dp).2]) p₀.le
      have h₂ : q * (q - α * q) ≤ q * q' := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dq).2]) q₀
      have h₃ : β * p ^ 2 ≤ 0.01 * p ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg p)
      have h₄ : α * q ^ 2 ≤ 0.01 * q ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
      nlinarith
    have pq : 2 * (p * q) ≤ p ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (p - q)]
    rcases eq_or_lt_of_le q₀ with hq | hq
    · have hq' : q' = 0 := by
        have h := dq
        rw [← hq, zero_sub, abs_neg, mul_zero] at h
        exact abs_nonpos_iff.1 h
      rw [← hq, hq']; simp; exact r₀
    · have D₀ : 0 < p * p' + q * q' := by positivity
      rw [div_le_iff₀ D₀]
      have : (α + β) * (p * q) ≤ 0.51 * (α + β) * (p * p' + q * q') := by
        have ab : 0 ≤ α + β := by positivity
        have : p * q ≤ 0.51 * (p * p' + q * q') := by nlinarith
        nlinarith
      linarith

/-- `atan2_fn`'s tier: the kernel's value and bound, and the inputs' relative roundings added. -/
noncomputable def atan2FpValue (b : Build) (size : AtanSize) (y x : ℚ) (ry rx : Reading) : ℝ :=
  b.atan2Value size.N (ry.double b y) (rx.double b x)
noncomputable def atan2FpBound (b : Build) (size : AtanSize) (y x : ℚ) (ry rx : Reading) : ℝ :=
  b.rnd (b.logAbsBound size.Atan2Rel size.Atan2Abs |atan2FpValue b size y x ry rx| + ((ry.rel + rx.rel : ℚ) : ℝ))

/-- **atan2 on the double tier**, for an x that is 0 or past 2^-64. -/
theorem atan2_result (b : Build) (size : AtanSize) {y x : ℚ} {ry rx : Reading} (hy : ry.Fits y) (hx : rx.Fits x)
    (x₀ : x = 0 ∨ 1 / 2 ^ 64 ≤ |(x : ℝ)|) :
    KernelResult (atan2FpValue b size y x ry rx) (atan2FpBound b size y x ry rx) (atan2R y x) := by
  have U₀ := U_pos; have hη := η_pos
  obtain ⟨Yd, ny, rY₀, rY₁⟩ := reading_near b hy
  obtain ⟨Xd, nx, rX₀, rX₁⟩ := reading_near b hx
  have sz := reading_size b hx x₀
  set Y := ry.double b y
  set X := rx.double b x
  have M := atan2_move ny nx rY₀ rY₁ rX₀ rX₁
  set v := atan2FpValue b size y x ry rx with hv
  have K : |v - atan2R Y X| ≤ 1.17 * ((((atanRel size.N : ℚ) : ℝ) + U) * |v| + ((atanAbs size.N : ℚ) : ℝ) + 1.61 * U)
      + 3 * tiny900 := atan2_kernel b size.h₁ size.h₂ (Y := Y) sz Yd Xd
  have R₀ := atanRel_nonneg size.N size.h₁ size.h₂
  have A₁ := atanAbs_ge size.N size.h₁ size.h₂
  have hR := size.hRel2; have hA := size.hAbs2; have hT := size.hTop.2
  have Rp : 0 ≤ size.Atan2Rel := by linarith
  have Ap : U ≤ size.Atan2Abs := by linarith
  obtain ⟨B₁, B₂⟩ := logAbsBound_ge b Rp hT Ap (v := |v|) (by rw [abs_abs]; linarith [U_pos])
  set B0 := b.logAbsBound size.Atan2Rel size.Atan2Abs |v|
  have c₀ : (0 : ℝ) ≤ ((ry.rel + rx.rel : ℚ) : ℝ) := by push_cast; linarith
  set c := ((ry.rel + rx.rel : ℚ) : ℝ) with hc
  have cv : c = ((ry.rel : ℚ) : ℝ) + ((rx.rel : ℚ) : ℝ) := by rw [hc]; push_cast; ring
  have B0d : IsDouble B0 := b.rnd_double _
  have g₁ : B0 ≤ b.rnd (B0 + c) := by
    calc B0 = b.rnd B0 := (b.rnd_eq B0d).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  have g₂ := rnd_ge b (by linarith [le_trans (by positivity) B₁] : 0 ≤ B0 + c)
  have tη : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e9 : 3 * tiny900 ≤ 0.001 * 2 ^ (-500 : ℤ) := tiny_bound
  -- |v| ≤ π and a little
  have vb : |v| ≤ 3.15 := by
    have F := ratioFacts size.N size.h₁ size.h₂
    have Rr : ((atanRel size.N : ℚ) : ℝ) ≤ 0.0003 := by rw [atanRel_eq]; have := F.P₁; rw [U_val]; linarith
    have Aa : ((atanAbs size.N : ℚ) : ℝ) ≤ 0.001 := by
      rw [atanAbs_eq, tMax_val]
      have : (atanAbsUnits : ℝ) * U ≤ 4.95 * U := mul_le_mul_of_nonneg_right atanAbsUnits_val.2 U₀.le
      have := F.PA₁; have := F.P₁
      rw [U_val] at *; linarith
    have h₀ := abs_sub_abs_le_abs_sub v (atan2R Y X)
    have h₁ := atan2R_abs_le Y X
    have h₂ : (((atanRel size.N : ℚ) : ℝ) + U) * |v| ≤ (0.0003 + 1 / 10 ^ 15) * |v| := by
      gcongr; rw [U_val]; norm_num
    have := pi_lt_d4
    have h₃ : 3 * tiny900 ≤ 0.001 := le_trans e9 (by
      have : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      linarith)
    rw [U_val] at *
    nlinarith
  refine ⟨atan2Value_double b size.N Y X, le_trans B₁ g₁, ?_, ?_⟩
  · change U * |v| ≤ b.rnd (B0 + c)
    have : U * |v| ≤ U * 3.15 := mul_le_mul_of_nonneg_left vb U₀.le
    have : 0 ≤ size.Atan2Rel * |v| := by positivity
    linarith
  · -- the kernel's error and the inputs' move
    have tri : |v - atan2R (y : ℝ) x| ≤ |v - atan2R Y X| + |atan2R Y X - atan2R (y : ℝ) x| := by
      calc _ = |(v - atan2R Y X) + (atan2R Y X - atan2R (y : ℝ) x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have s₁ : (((atanRel size.N : ℚ) : ℝ) + U) * |v| ≤ 1.001 * size.Atan2Rel * |v| := by gcongr
    have s₂ : 0 ≤ size.Atan2Rel * |v| := by positivity
    change |v - atan2R (y : ℝ) x| ≤ 1.2 * b.rnd (B0 + c)
    rw [← cv] at M
    have : U * (B0 + c) ≤ 1 / 10 ^ 15 * (B0 + c) :=
      mul_le_mul_of_nonneg_right (by rw [U_val]; norm_num) (by linarith [le_trans (by positivity) B₁])
    linarith

end Libq
