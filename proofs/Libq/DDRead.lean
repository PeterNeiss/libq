module

public import Libq.DDLog
public import Libq.FpDecide

/-!
# What the double-double tier reads and decides

`dd_of`, `dd_read`, the notch's factor, and `dd_decide` on a kernel's result (include/q/math/detail/tiers.hpp): an input
is read within 2^-100 of itself, and the value index of a result keeps the margin that the decision counts on.
-/

@[expose] public section

namespace Libq

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `dd_of` of a 64-bit integer: its parts of 32 bits. -/
def intDD (n : ℤ) : DD α := b.fastTwoSum ((n - n % 2 ^ 32 : ℤ) : α) ((n % 2 ^ 32 : ℤ) : α)
/-- `dd_of` of a 128-bit integer: its high limb and its low one, taken as signed. -/
def wideDD (n : ℤ) : DD α :=
  let hi := (n + 2 ^ 63) / 2 ^ 64
  let h := b.intDD hi
  b.ddAdd ⟨b.rnd (h.hi * 2 ^ 64), b.rnd (h.lo * 2 ^ 64)⟩ (b.intDD (n - hi * 2 ^ 64))
/-- A part of a notch: exactly up to 64 bits, else its top 106. -/
def partDD (n : ℕ) : DD α := if n < 2 ^ 64 then b.intDD n else b.ofFixed n 0

end Machine

/-- How `dd_read` reads an input: a value that is a double, a fraction `n/d`, or index `j` on the notch `p/q`, where `j`
has up to `bits` bits (`index_bits`). -/
inductive DdReading
  | exact
  | ratio (n : ℤ) (d : ℕ)
  | index (bits p q : ℕ) (j : ℤ)

def DdReading.Fits (x : ℚ) : DdReading → Prop
  | .exact => IsDouble x
  | .ratio n d => 0 < d ∧ d < 2 ^ 64 ∧ |n| < 2 ^ 64 ∧ x = n / d
  | .index bits p q j => 0 < p ∧ 0 < q ∧ p < 2 ^ 256 ∧ q < 2 ^ 256 ∧ |j| < 2 ^ bits ∧ bits ≤ 126 ∧ x = j * p / q

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- The value index as a double-double. -/
def indexDD (bits : ℕ) (j : ℤ) : DD α := if bits ≤ 53 then ⟨j, 0⟩ else if bits ≤ 63 then b.intDD j else b.wideDD j

/-- A power of two over another. -/
def isDyadic (p q : ℕ) : Prop := p = 2 ^ p.log2 ∧ q = 2 ^ q.log2
instance (p q : ℕ) : Decidable (isDyadic p q) := inferInstanceAs (Decidable (_ ∧ _))

/-- `dd_read`. -/
def ddRead (x : α) : DdReading → DD α
  | .exact => ⟨x, 0⟩
  | .ratio n d => let q := b.ddDiv (b.intDD |n|) (b.intDD d); if n < 0 then ddNeg q else q
  | .index bits p q j =>
    let i := b.indexDD bits j
    let P := b.partDD p
    if isDyadic p q then ⟨b.rnd (i.hi * (p / q)), b.rnd (i.lo * (p / q))⟩
    else if bits ≤ 53 ∧ P.lo = 0 then b.ddDiv (b.twoProd i.hi P.hi) (b.partDD q)
    else b.ddDiv (b.ddMul i P) (b.partDD q)

end Machine

/-! ## Integers -/

theorem intDD_spec (b : Build) {n : ℤ} (h : |n| ≤ 2 ^ 64) : (b.intDD n).Ok ∧ (b.intDD n).val = n := by
  have m₀ := Int.emod_nonneg n (by norm_num : (2 ^ 32 : ℤ) ≠ 0)
  have m₁ := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 2 ^ 32)
  have d := Int.emod_add_ediv_mul n (2 ^ 32)
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have low : IsDouble ((n % 2 ^ 32 : ℤ) : ℝ) := isDouble_int (by rw [abs_of_nonneg m₀]; omega)
  have e : n - n % 2 ^ 32 = n / 2 ^ 32 * 2 ^ 32 := by omega
  have high : IsDouble ((n - n % 2 ^ 32 : ℤ) : ℝ) := by
    have : IsDouble (((n / 2 ^ 32 : ℤ) : ℝ) * 2 ^ (32 : ℤ)) := by
      refine isDouble_of_le ?_ (by norm_num)
      rw [abs_le]; constructor <;> omega
    have c : ((n / 2 ^ 32 * 2 ^ 32 : ℤ) : ℝ) = ((n / 2 ^ 32 : ℤ) : ℝ) * 2 ^ (32 : ℤ) := by push_cast; norm_num
    rw [e, c]; exact this
  have l : Leads ((n - n % 2 ^ 32 : ℤ) : ℝ) ((n % 2 ^ 32 : ℤ) : ℝ) := by
    by_cases z : n / 2 ^ 32 = 0
    · refine .inr (.inl ?_); rw [e, z]; simp
    · refine .inl ?_
      rw [← Int.cast_abs, ← Int.cast_abs, e]
      have : |n % 2 ^ 32| ≤ |n / 2 ^ 32 * 2 ^ 32| := by
        rw [abs_of_nonneg m₀, abs_mul]
        have := Int.one_le_abs z
        norm_num at *; omega
      exact_mod_cast this
  obtain ⟨s₁, s₂, -⟩ := b.fastTwoSum_spec high low l
  refine ⟨s₁, ?_⟩
  change (b.fastTwoSum _ _).val = _
  rw [s₂]; push_cast; ring

theorem ddAdd_nearest (b : Build) {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) (hc : |x.hi| + |y.hi| ≤ 1000 * |x.hi + y.hi| + Build.slack) :
    (b.ddAdd x y).Nearest := by
  obtain ⟨X, Y, h₁, h₂, h₃, h₄, -⟩ := b.ddAdd_form hx hy hc
  rw [h₄]; exact b.fastTwoSum_nearest h₁ h₂ h₃

theorem wideDD_spec (b : Build) {n : ℤ} (h : |n| < 2 ^ 126) :
    (b.wideDD n).Ok ∧ (b.wideDD n).Nearest ∧ |(b.wideDD n).val - n| ≤ 3.1 / 2 ^ 106 * |(n : ℝ)| := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  set hi := (n + 2 ^ 63) / 2 ^ 64 with hhi
  have r₁ : -2 ^ 63 ≤ n - hi * 2 ^ 64 ∧ n - hi * 2 ^ 64 < 2 ^ 63 := by omega
  have r₂ : |hi| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> omega
  obtain ⟨a₁, a₂⟩ := intDD_spec b (n := hi) (r₂.trans (by norm_num))
  obtain ⟨c₁, c₂⟩ := intDD_spec b (n := n - hi * 2 ^ 64) (by rw [abs_le]; constructor <;> omega)
  have hU := U_val
  unfold Machine.wideDD
  dsimp only
  rw [← hhi]
  set H := b.intDD hi
  set L := b.intDD (n - hi * 2 ^ 64)
  have sc : ∀ {x : ℝ}, IsDouble x → b.rnd (x * 2 ^ 64) = x * 2 ^ 64 := fun hx => by
    have := hx.mul_zpow (k := 64) (by norm_num); exact b.rnd_eq (by exact_mod_cast this)
  rw [sc a₁.hi, sc a₁.lo]
  have Hs : (⟨H.hi * 2 ^ 64, H.lo * 2 ^ 64⟩ : DD ℝ).Ok ∧ (⟨H.hi * 2 ^ 64, H.lo * 2 ^ 64⟩ : DD ℝ).val = hi * 2 ^ 64 := by
    refine ⟨⟨by rw [← sc a₁.hi]; exact b.rnd_double _, by rw [← sc a₁.lo]; exact b.rnd_double _, ?_⟩, ?_⟩
    · change |H.lo * 2 ^ 64| ≤ U * |H.hi * 2 ^ 64|
      rw [abs_mul, abs_mul, ← mul_assoc]; gcongr; exact a₁.small
    · rw [← a₂]; unfold DD.val; ring
  set K : DD ℝ := ⟨H.hi * 2 ^ 64, H.lo * 2 ^ 64⟩
  have k₁ := Hs.1.hi_le
  have k₂ := c₁.hi_le
  rw [Hs.2, hU] at k₁
  rw [c₂, hU] at k₂
  -- the high limb outweighs the low one, or is 0
  have parts : |(hi : ℝ) * 2 ^ 64| + |((n - hi * 2 ^ 64 : ℤ) : ℝ)| ≤ 3 * |(n : ℝ)| ∧ (hi = 0 ∨ |((n - hi * 2 ^ 64 : ℤ) : ℝ)| ≤ 1 / 2 * |(hi : ℝ) * 2 ^ 64|) := by
    have z : |hi * 2 ^ 64| + |n - hi * 2 ^ 64| ≤ 3 * |n| ∧ (hi = 0 ∨ 2 * |n - hi * 2 ^ 64| ≤ |hi * 2 ^ 64|) := by
      rcases lt_trichotomy hi 0 with h | h | h
      · rw [abs_of_nonpos (by omega : hi * 2 ^ 64 ≤ 0), abs_of_nonpos (by omega : n ≤ 0)]
        rcases abs_cases (n - hi * 2 ^ 64) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> constructor <;> omega
      · have := abs_nonneg n; rw [h]; simp; omega
      · rw [abs_of_nonneg (by omega : 0 ≤ hi * 2 ^ 64), abs_of_nonneg (by omega : 0 ≤ n)]
        rcases abs_cases (n - hi * 2 ^ 64) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> constructor <;> omega
    obtain ⟨z₁, z₂⟩ := z
    constructor
    · have : ((|hi * 2 ^ 64| + |n - hi * 2 ^ 64| : ℤ) : ℝ) ≤ ((3 * |n| : ℤ) : ℝ) := by exact_mod_cast z₁
      push_cast at this ⊢; norm_num at this ⊢; linarith
    · refine z₂.imp id fun z₂ => ?_
      have : ((2 * |n - hi * 2 ^ 64| : ℤ) : ℝ) ≤ ((|hi * 2 ^ 64| : ℤ) : ℝ) := by exact_mod_cast z₂
      push_cast at this ⊢; norm_num at this ⊢; linarith
  obtain ⟨p₁, p₂⟩ := parts
  have s := Build.slack_pos
  have cancel : |K.hi| + |L.hi| ≤ 1000 * |K.hi + L.hi| + Build.slack := by
    rcases p₂ with h | h
    · have : K.hi = 0 := by
        rw [h] at k₁
        simp only [Int.cast_zero, zero_mul, abs_zero, mul_zero] at k₁
        exact abs_nonpos_iff.1 k₁
      rw [this, abs_zero, zero_add, zero_add]; linarith [abs_nonneg L.hi]
    · have k₃ := Hs.1.val_le
      rw [Hs.2, hU] at k₃
      have : |K.hi| ≤ |K.hi + L.hi| + |L.hi| := by
        calc |K.hi| = |(K.hi + L.hi) - L.hi| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      linarith [abs_nonneg K.hi]
  obtain ⟨o₁, o₂⟩ := b.ddAdd_err Hs.1 c₁ cancel
  refine ⟨o₁, ddAdd_nearest b Hs.1 c₁ cancel, ?_⟩
  have e : (hi : ℝ) * 2 ^ 64 + ((n - hi * 2 ^ 64 : ℤ) : ℝ) = n := by push_cast; ring
  by_cases size : |n| ≤ 2 ^ 100
  · -- no sum needs more than 53 bits past the first one's
    have hib : |hi| ≤ 2 ^ 37 := by rw [abs_le] at size ⊢; constructor <;> omega
    have dh : IsDouble (hi : ℝ) := isDouble_int (hib.trans (by norm_num))
    have Hh : H.hi = hi := by
      change b.rnd (((hi - hi % 2 ^ 32 : ℤ) : ℝ) + ((hi % 2 ^ 32 : ℤ) : ℝ)) = hi
      have : ((hi - hi % 2 ^ 32 : ℤ) : ℝ) + ((hi % 2 ^ 32 : ℤ) : ℝ) = hi := by push_cast; ring
      rw [this]; exact b.rnd_eq dh
    have Hl : H.lo = 0 := by have := a₂; unfold DD.val at this; rw [Hh] at this; linarith
    have Kh : K.hi = ((hi * 2 ^ 64 : ℤ) : ℝ) := by change H.hi * 2 ^ 64 = _; rw [Hh]; push_cast; ring
    have Kl : K.lo = 0 := by change H.lo * 2 ^ 64 = _; rw [Hl, zero_mul]
    obtain ⟨L₁, L₂⟩ : Mult 0 L.hi ∧ Mult 0 L.lo := by
      have he : (-1074 : ℤ) ≤ 0 := by norm_num
      have i : ∀ k : ℤ, Mult 0 (k : ℝ) := fun k => ⟨k, by simp⟩
      exact ⟨b.rnd_mult' ((i _).add (i _)) he, b.rnd_mult' ((i _).sub (b.rnd_mult' ((b.rnd_mult' ((i _).add (i _)) he).sub (i _)) he)) he⟩
    obtain ⟨s₁, s₂, s₃⟩ := b.twoSum_spec Hs.1.hi c₁.hi
    obtain ⟨t₁, t₂, t₃⟩ := b.twoSum_spec Hs.1.lo c₁.lo
    change (b.ddAdd K L).Ok at o₁
    have shape : b.ddAdd K L = b.fastTwoSum (b.fastTwoSum (b.twoSum K.hi L.hi).hi (b.rnd ((b.twoSum K.hi L.hi).lo + (b.twoSum K.lo L.lo).hi))).hi
      (b.rnd ((b.fastTwoSum (b.twoSum K.hi L.hi).hi (b.rnd ((b.twoSum K.hi L.hi).lo + (b.twoSum K.lo L.lo).hi))).lo + (b.twoSum K.lo L.lo).lo)) := rfl
    have th : (b.twoSum K.lo L.lo).hi = L.lo := by
      change b.rnd (K.lo + L.lo) = _; rw [Kl, zero_add]; exact b.rnd_eq c₁.lo
    have tl : (b.twoSum K.lo L.lo).lo = 0 := by
      have h : (b.twoSum K.lo L.lo).hi + (b.twoSum K.lo L.lo).lo = K.lo + L.lo := t₂
      rw [th] at h; linarith
    rw [shape, th, tl, add_zero]
    set S := b.twoSum K.hi L.hi
    have Sv : S.hi + S.lo = K.hi + L.hi := s₂
    have Km : Mult 0 K.hi := ⟨hi * 2 ^ 64, by rw [Kh]; simp⟩
    have Sh : Mult 0 S.hi := by rw [show S.hi = b.rnd (K.hi + L.hi) from rfl]; exact b.rnd_mult' (Km.add L₁) (by norm_num)
    have Sl : Mult 0 S.lo := by
      have : S.lo = K.hi + L.hi - S.hi := by linarith
      rw [this]; exact (Km.add L₁).sub Sh
    -- the sizes
    have lowb : |((n - hi * 2 ^ 64 : ℤ) : ℝ)| ≤ 2 ^ 63 := by
      have : |n - hi * 2 ^ 64| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    have Kb : |K.hi| ≤ 2 ^ 101 := by
      have : |hi * 2 ^ 64| ≤ 2 ^ 101 := by rw [abs_le] at hib ⊢; constructor <;> omega
      rw [Kh]; exact_mod_cast this
    have Lb : |L.hi| ≤ 2 ^ 64 := by norm_num at lowb k₂ ⊢; linarith
    have Llb := c₁.small
    have Slb := s₁.small
    have Shb : |S.hi| ≤ 1.001 * (|K.hi| + |L.hi|) := by
      have r := (b.sum_err Hs.1.hi c₁.hi).1
      have a := abs_add_le K.hi L.hi
      have d := abs_sub_abs_le_abs_sub (b.rnd (K.hi + L.hi)) (K.hi + L.hi)
      change |b.rnd (K.hi + L.hi)| ≤ _
      rw [hU] at r; linarith [abs_nonneg K.hi, abs_nonneg L.hi]
    have sum : IsDouble (S.lo + L.lo) := by
      refine (Sl.add L₂).double (by norm_num) ((abs_add_le _ _).trans ?_)
      rw [hU] at Llb Slb; norm_num at Kb Lb ⊢; linarith
    rw [b.rnd_eq sum]
    obtain ⟨f₁, f₂, -⟩ := b.fastTwoSum_spec s₁.hi sum (Build.leads_of (by
      have r := (b.sum_err Hs.1.hi c₁.hi).1
      have d := abs_sub_abs_le_abs_sub (K.hi + L.hi) (b.rnd (K.hi + L.hi))
      rw [abs_sub_comm] at d
      have a := abs_add_le S.lo L.lo
      have hs : S.hi = b.rnd (K.hi + L.hi) := rfl
      rw [← hs] at r d
      rw [hU] at r Llb Slb; linarith [abs_nonneg K.hi]))
    rw [b.rnd_eq f₁.lo]
    obtain ⟨-, g₂, -⟩ := b.fastTwoSum_spec f₁.hi f₁.lo (Build.leads_of (by
      have := f₁.small; rw [hU] at this; linarith [abs_nonneg (b.fastTwoSum S.hi (S.lo + L.lo)).hi]))
    rw [g₂]
    have F : (b.fastTwoSum S.hi (S.lo + L.lo)).hi + (b.fastTwoSum S.hi (S.lo + L.lo)).lo = S.hi + (S.lo + L.lo) := f₂
    have Lv : L.hi + L.lo = ((n - hi * 2 ^ 64 : ℤ) : ℝ) := c₂
    have total : S.hi + (S.lo + L.lo) = n := by
      rw [← e, ← Lv, ← add_assoc, Sv, Kh]; push_cast; ring
    rw [F, total, sub_self, abs_zero]; positivity
  have s₁ : (2 : ℝ) ^ 100 ≤ |(n : ℝ)| := by have := (not_le.1 size).le; exact_mod_cast this
  have p₃ : |(hi : ℝ) * 2 ^ 64| + |((n - hi * 2 ^ 64 : ℤ) : ℝ)| ≤ 1.000001 * |(n : ℝ)| := by
    have l : |((n - hi * 2 ^ 64 : ℤ) : ℝ)| ≤ 2 ^ 63 := by
      have : |n - hi * 2 ^ 64| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    have h : |(hi : ℝ) * 2 ^ 64| ≤ |(n : ℝ)| + |((n - hi * 2 ^ 64 : ℤ) : ℝ)| := by
      calc |(hi : ℝ) * 2 ^ 64| = |(n : ℝ) - ((n - hi * 2 ^ 64 : ℤ) : ℝ)| := by rw [← e]; congr 1; ring
        _ ≤ _ := abs_sub _ _
    generalize |((n - hi * 2 ^ 64 : ℤ) : ℝ)| = y at *
    generalize |(hi : ℝ) * 2 ^ 64| = x at *
    norm_num at l s₁ ⊢; linarith
  rw [Hs.2, c₂, UU_val] at o₂
  rw [e] at o₂
  refine o₂.trans ?_
  have X := abs_nonneg ((hi : ℝ) * 2 ^ 64)
  have Y := abs_nonneg ((n - hi * 2 ^ 64 : ℤ) : ℝ)
  generalize |(hi : ℝ) * 2 ^ 64| = x at *
  generalize |((n - hi * 2 ^ 64 : ℤ) : ℝ)| = y at *
  linarith only [k₁, k₂, p₃, X, Y]

theorem partDD_spec (b : Build) (n : ℕ) :
    (b.partDD n).Ok ∧ |(b.partDD n).val - n| ≤ 2 / 2 ^ 106 * n := by
  unfold Machine.partDD
  split_ifs with hn
  · obtain ⟨a₁, a₂⟩ := intDD_spec b (n := n) (by rw [Nat.abs_cast]; exact_mod_cast hn.le)
    refine ⟨a₁, ?_⟩
    rw [a₂]; simp
  · obtain ⟨a₁, a₂⟩ := ofFixed_err b (n : ℤ) (S := 0) (by norm_num)
    refine ⟨a₁, ?_⟩
    simp only [pow_zero, div_one, Int.cast_natCast, Nat.abs_cast] at a₂
    refine a₂.trans (le_of_eq ?_)
    norm_num

/-! ## An input -/

/-- Neither ±1 is nearer the value than the high part. -/
def DD.Ones (x : DD ℝ) : Prop := |x.lo| ≤ |1 - x.val| ∧ |x.lo| ≤ |-1 - x.val|

theorem DD.Nearest.ones {x : DD ℝ} (h : x.Nearest) : x.Ones :=
  have d : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  ⟨h 1 d, h (-1) d.neg⟩
theorem DD.Ones.neg {x : DD ℝ} (h : x.Ones) : (Machine.ddNeg x).Ones := by
  have e : (Machine.ddNeg x).val = -x.val := by unfold DD.val Machine.ddNeg; ring
  unfold DD.Ones
  rw [e]
  change |(-x.lo)| ≤ _ ∧ |(-x.lo)| ≤ _
  rw [abs_neg]
  exact ⟨h.2.trans (le_of_eq (by rw [← abs_neg]; congr 1; ring)), h.1.trans (le_of_eq (by rw [← abs_neg]; congr 1; ring))⟩

/-- A quotient of two double-doubles, each as near its value as the reading's parts are. -/
theorem ratio_near' (b : Build) {N D : DD ℝ} {n d e f g : ℝ} (hN : N.Ok) (hD : D.Ok) (n₀ : n = 0 ∧ N = ⟨0, 0⟩ ∨ 1 ≤ |n|)
    (d₀ : 1 ≤ d) (d₁ : d ≤ 2 ^ 256) (hn : |N.val - n| ≤ e / 2 ^ 106 * |n|) (hd : |D.val - d| ≤ f / 2 ^ 106 * d)
    (e₁ : e ≤ 20) (f₁ : f ≤ 20) (ef : e + f ≤ g) :
    (b.ddDiv N D).Ok ∧ (b.ddDiv N D).Nearest ∧ |(b.ddDiv N D).val - n / d| ≤ (21.6 + 1.01 * g) / 2 ^ 106 * |n / d| := by
  have hU := U_val
  have big : (2 : ℝ) ^ 256 * 4 ≤ 2 ^ (400 : ℤ) := by
    calc (2 : ℝ) ^ 256 * 4 = 2 ^ (256 : ℤ) * 2 ^ (2 : ℤ) := by norm_cast
      _ = 2 ^ (258 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have tiny : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (-400 : ℤ) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have dP : 0 < d := by linarith
  have fd : f / 2 ^ 106 * d ≤ 1e-30 * d := by
    gcongr; rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have en : e / 2 ^ 106 * |n| ≤ 1e-30 * |n| := by
    gcongr; rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  obtain ⟨v₁, v₂⟩ := abs_le.1 (hd.trans fd)
  have Dv : 0 < D.val := by norm_num at v₁ ⊢; linarith
  have Dh := hD.hi_near
  rw [abs_of_pos Dv, hU] at Dh
  obtain ⟨w₁, w₂⟩ := abs_le.1 Dh
  have y₁ : 1 / 2 * d ≤ D.hi := by norm_num at v₁ v₂ ⊢; linarith
  have y₂ : D.hi ≤ 2 * d := by norm_num at v₁ v₂ ⊢; linarith
  have ya : |D.hi| = D.hi := abs_of_pos (by linarith)
  have N₁ := abs_sub_abs_le_abs_sub N.val n
  have N₂ := abs_sub_abs_le_abs_sub n N.val
  rw [abs_sub_comm] at N₂
  have Nh := hN.hi_le
  have Nv := hN.val_le
  rw [hU] at Nh Nv
  have x₀ : N.hi = 0 ∨ 2 ^ (-400 : ℤ) ≤ |N.hi| := by
    rcases n₀ with ⟨-, h⟩ | h
    · exact .inl (by rw [h])
    · refine .inr (tiny.trans ?_)
      norm_num at en N₁ N₂ Nv ⊢; linarith [abs_nonneg N.hi]
  obtain ⟨q₁, qn, q₂⟩ := b.ddDiv_err' hN hD x₀ (by rw [ya]; exact tiny.trans (by linarith only [y₁, d₀]))
    (by rw [ya]; exact y₂.trans (le_trans (by linarith only [d₁, (by positivity : (0 : ℝ) ≤ 2 ^ 256)]) big))
  refine ⟨q₁, qn, ?_⟩
  rw [UU_val] at q₂
  set q := (b.ddDiv N D).val
  have n₁ := abs_nonneg n
  have Nb : |N.hi| ≤ 1.0001 * |n| := by norm_num at en N₁ Nh ⊢; linarith [abs_nonneg N.val]
  -- |q|·d against |n|
  have qd : |q| * d ≤ 1.001 * |n| := by
    have h₁ : |q * D.val| ≤ |N.val| + |q * D.val - N.val| := by
      calc |q * D.val| = |N.val + (q * D.val - N.val)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_of_pos Dv] at h₁
    have h₂ : |q| * (0.9999 * d) ≤ |q| * D.val := by gcongr; norm_num at v₁ ⊢; linarith
    norm_num at en N₁ q₂ h₁ h₂ ⊢; linarith
  have e₀ : q - n / d = ((q * D.val - N.val) + (N.val - n) - q * (D.val - d)) / d := by field_simp; ring
  have h₃ : |q * (D.val - d)| ≤ 1.001 * (f / 2 ^ 106 * |n|) := by
    rw [abs_mul]
    have f₀ : 0 ≤ f / 2 ^ 106 := by
      by_contra hc; push Not at hc
      nlinarith [abs_nonneg (D.val - d)]
    calc _ ≤ |q| * (f / 2 ^ 106 * d) := by gcongr
      _ = f / 2 ^ 106 * (|q| * d) := by ring
      _ ≤ f / 2 ^ 106 * (1.001 * |n|) := by gcongr
      _ = _ := by ring
  rw [e₀, abs_div, abs_of_pos dP, abs_div, abs_of_pos dP, ← mul_div_assoc]
  gcongr
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have s : e / 2 ^ 106 * |n| + 1.001 * (f / 2 ^ 106 * |n|) ≤ (g + 0.021) / 2 ^ 106 * |n| := by
    have f₀ : 0 ≤ f / 2 ^ 106 * |n| ∨ f / 2 ^ 106 * |n| ≤ 0 := le_total _ _
    have : (e + f) / 2 ^ 106 * |n| ≤ g / 2 ^ 106 * |n| := by gcongr
    have : f / 2 ^ 106 * |n| ≤ 20 / 2 ^ 106 * |n| := by gcongr
    have : (e + f) / 2 ^ 106 * |n| = e / 2 ^ 106 * |n| + f / 2 ^ 106 * |n| := by ring
    have : (0 : ℝ) ≤ 1 / 2 ^ 106 * |n| := by positivity
    have : (g + 0.021) / 2 ^ 106 * |n| = g / 2 ^ 106 * |n| + 0.021 / 2 ^ 106 * |n| := by ring
    linarith
  have r : (21.6 + 1.01 * g) / 2 ^ 106 * |n| = 21.6 / 2 ^ 106 * |n| + 1.01 * (g / 2 ^ 106 * |n|) := by ring
  have r' : (g + 0.021) / 2 ^ 106 * |n| = g / 2 ^ 106 * |n| + 0.021 / 2 ^ 106 * |n| := by ring
  have g₀ : 0 ≤ g / 2 ^ 106 * |n| := by
    have e₀ : 0 ≤ e / 2 ^ 106 * |n| := (abs_nonneg _).trans hn
    have f₀ : 0 ≤ f / 2 ^ 106 * d := (abs_nonneg _).trans hd
    have f₂ : 0 ≤ f := by
      by_contra hc; push Not at hc
      have : f / 2 ^ 106 * d < 0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hc (by positivity)) dP
      linarith
    have : (e + f) / 2 ^ 106 * |n| ≤ g / 2 ^ 106 * |n| := by gcongr
    have : (e + f) / 2 ^ 106 * |n| = e / 2 ^ 106 * |n| + f / 2 ^ 106 * |n| := by ring
    have : 0 ≤ f / 2 ^ 106 * |n| := by positivity
    linarith
  rw [r]; rw [r'] at s
  linarith

theorem ratio_near (b : Build) {N D : DD ℝ} {n d e f g : ℝ} (hN : N.Ok) (hD : D.Ok) (n₀ : n = 0 ∧ N = ⟨0, 0⟩ ∨ 1 ≤ |n|)
    (d₀ : 1 ≤ d) (d₁ : d ≤ 2 ^ 256) (hn : |N.val - n| ≤ e / 2 ^ 106 * |n|) (hd : |D.val - d| ≤ f / 2 ^ 106 * d)
    (e₁ : e ≤ 20) (f₁ : f ≤ 20) (ef : e + f ≤ g) :
    (b.ddDiv N D).Ok ∧ |(b.ddDiv N D).val - n / d| ≤ (21.6 + 1.01 * g) / 2 ^ 106 * |n / d| :=
  have h := ratio_near' b hN hD n₀ d₀ d₁ hn hd e₁ f₁ ef
  ⟨h.1, h.2.2⟩

/-! ### Integers in double-double -/

theorem fastTwoSum_mult (b : Build) {x y : ℝ} {e : ℤ} (hx : Mult e x) (hy : Mult e y) (he : -1074 ≤ e) :
    Mult e (b.fastTwoSum x y).hi ∧ Mult e (b.fastTwoSum x y).lo :=
  ⟨b.rnd_mult' (hx.add hy) he, b.rnd_mult' (hy.sub (b.rnd_mult' ((b.rnd_mult' (hx.add hy) he).sub hx) he)) he⟩

theorem twoSum_mult (b : Build) {x y : ℝ} {e : ℤ} (hx : Mult e x) (hy : Mult e y) (he : -1074 ≤ e) :
    Mult e (b.twoSum x y).hi ∧ Mult e (b.twoSum x y).lo := by
  have hs := b.rnd_mult' (hx.add hy) he
  have ht := b.rnd_mult' (hs.sub hx) he
  exact ⟨hs, b.rnd_mult' ((b.rnd_mult' (hx.sub (b.rnd_mult' (hs.sub ht) he)) he).add (b.rnd_mult' (hy.sub ht) he)) he⟩

/-- Both parts integers. -/
def DD.Whole (x : DD ℝ) : Prop := Mult 0 x.hi ∧ Mult 0 x.lo

theorem intDD_whole (b : Build) (n : ℤ) : (b.intDD n).Whole :=
  fastTwoSum_mult b ⟨n - n % 2 ^ 32, by simp⟩ ⟨n % 2 ^ 32, by simp⟩ (by norm_num)

theorem wideDD_whole (b : Build) (n : ℤ) : (b.wideDD n).Whole := by
  have he : (-1074 : ℤ) ≤ 0 := by norm_num
  have two : ∀ {x : ℝ}, Mult 0 x → Mult 0 (b.rnd (x * 2 ^ 64)) := fun ⟨m, hm⟩ =>
    b.rnd_mult' ⟨m * 2 ^ 64, by rw [hm]; push_cast; ring⟩ he
  obtain ⟨h₁, h₂⟩ := intDD_whole b ((n + 2 ^ 63) / 2 ^ 64)
  obtain ⟨l₁, l₂⟩ := intDD_whole b (n - (n + 2 ^ 63) / 2 ^ 64 * 2 ^ 64)
  obtain ⟨s₁, s₂⟩ := twoSum_mult b (two h₁) l₁ he
  obtain ⟨t₁, t₂⟩ := twoSum_mult b (two h₂) l₂ he
  obtain ⟨u₁, u₂⟩ := fastTwoSum_mult b s₁ (b.rnd_mult' (s₂.add t₁) he) he
  exact fastTwoSum_mult b u₁ (b.rnd_mult' (u₂.add t₂) he) he

theorem indexDD_spec (b : Build) {bits : ℕ} {j : ℤ} (h : |j| < 2 ^ bits) (hb : bits ≤ 126) :
    (b.indexDD bits j).Ok ∧ (b.indexDD bits j).Whole ∧ |(b.indexDD bits j).val - j| ≤ 3.1 / 2 ^ 106 * |(j : ℝ)|
      ∧ (j = 0 → b.indexDD bits j = ⟨0, 0⟩) := by
  have z₁ : b.intDD 0 = ⟨0, 0⟩ := by simp [Machine.intDD, Machine.fastTwoSum, b.rnd_zero]
  have le : ∀ {m n : ℕ}, m ≤ n → (2 : ℤ) ^ m ≤ 2 ^ n := fun h => pow_le_pow_right₀ (by norm_num) h
  unfold Machine.indexDD
  split_ifs with h₁ h₂
  · have hj : |j| ≤ 2 ^ 53 := h.le.trans (le h₁)
    refine ⟨⟨isDouble_int hj, isDouble_zero, by simp [mul_nonneg U_pos.le]⟩, ⟨⟨j, by simp⟩, ⟨0, by simp⟩⟩, ?_, by rintro rfl; simp⟩
    simp only [DD.val, add_zero, sub_self, abs_zero]; positivity
  · obtain ⟨a₁, a₂⟩ := intDD_spec b (n := j) ((h.le.trans (le h₂)).trans (by norm_num))
    refine ⟨a₁, intDD_whole b j, ?_, by rintro rfl; exact z₁⟩
    rw [a₂, sub_self, abs_zero]; positivity
  · obtain ⟨a₁, -, a₂⟩ := wideDD_spec b (n := j) (h.trans_le (le hb))
    refine ⟨a₁, wideDD_whole b j, a₂, ?_⟩
    rintro rfl
    simp [Machine.wideDD, z₁, Machine.ddAdd, Machine.twoSum, Machine.fastTwoSum, b.rnd_zero]

theorem indexDD_nearest (b : Build) {bits : ℕ} {j : ℤ} (h : |j| < 2 ^ bits) (hb : bits ≤ 126) : (b.indexDD bits j).Nearest := by
  have le : ∀ {m n : ℕ}, m ≤ n → (2 : ℤ) ^ m ≤ 2 ^ n := fun h => pow_le_pow_right₀ (by norm_num) h
  unfold Machine.indexDD
  split_ifs with h₁ h₂
  · exact fun d _ => by simp
  · obtain ⟨-, a₂⟩ := intDD_spec b (n := j) ((h.le.trans (le h₂)).trans (by norm_num))
    intro d hd
    have e : (b.intDD j).hi = b.rnd j := by
      change b.rnd (((j - j % 2 ^ 32 : ℤ) : ℝ) + ((j % 2 ^ 32 : ℤ) : ℝ)) = _
      congr 1; push_cast; ring
    have l : (b.intDD j).lo = -(b.rnd j - j) := by have := a₂; unfold DD.val at this; rw [e] at this; linarith
    rw [a₂, l, abs_neg]; exact b.rnd_nearest _ d hd
  · exact (wideDD_spec b (n := j) (h.trans_le (le hb))).2.1

/-- The product of two integer doubles is exact, and normalised. -/
theorem twoProd_whole (b : Build) {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) (mx : Mult 0 x) (my : Mult 0 y) :
    (b.twoProd x y).Ok ∧ (b.twoProd x y).val = x * y := by
  have rep : ∀ {x : ℝ}, IsDouble x → Mult 0 x → ∃ e : ℤ, 0 ≤ e ∧ Mult e x ∧ |x| ≤ 2 ^ 53 * 2 ^ e := fun {x} hx mx => by
    obtain ⟨e, -, me, be⟩ := hx.mult
    have be' : |x| ≤ 2 ^ 53 * 2 ^ e := be.trans (by gcongr; norm_num)
    rcases le_total 0 e with h | h
    · exact ⟨e, h, me, be'⟩
    · exact ⟨0, le_rfl, mx, be'.trans (by gcongr; norm_num)⟩
  obtain ⟨e, he, me, be⟩ := rep hx mx
  obtain ⟨f, hf, mf, bf⟩ := rep hy my
  have m := me.mul mf
  have size : |x * y| ≤ 2 ^ 53 * 2 ^ 53 * 2 ^ (e + f) := by
    rw [zpow_add₀ (by norm_num)]
    exact (abs_mul_le be bf).trans (le_of_eq (by ring))
  by_cases z : x * y = 0
  · have : b.twoProd x y = ⟨0, 0⟩ := by unfold Machine.twoProd; simp [z, b.rnd_zero]
    rw [this, z]
    exact ⟨⟨isDouble_zero, isDouble_zero, by simp⟩, by simp [DD.val]⟩
  have one : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x * y| := by
    have : Mult 0 (x * y) := by simpa using mx.mul my
    refine le_trans ?_ (this.le_abs z)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have d : IsDouble (x * y - b.rnd (x * y)) := by
    refine (m.sub (b.rnd_mult' m (by omega))).double (by omega) ?_
    rw [abs_sub_comm]
    refine (b.rnd_err_normal one).trans ?_
    calc _ ≤ U * (2 ^ 53 * 2 ^ 53 * 2 ^ (e + f)) := by have := U_pos; gcongr
      _ = _ := by rw [U_val]; ring
  have l : (b.twoProd x y).lo = x * y - b.rnd (x * y) := b.rnd_eq d
  refine ⟨⟨b.rnd_double _, b.rnd_double _, ?_⟩, ?_⟩
  · rw [l]; exact b.rnd_err_result one
  · unfold DD.val; rw [l]; change b.rnd (x * y) + _ = _; ring

theorem partDD_whole (b : Build) (n : ℕ) : (b.partDD n).Whole := by
  unfold Machine.partDD
  split_ifs
  · exact intDD_whole b n
  · have m : ∀ k e : ℕ, Mult 0 ((k : ℝ) * 2 ^ ((e : ℤ) - ((0 : ℕ) : ℤ))) := fun k e =>
      ⟨k * 2 ^ e, by push_cast; simp⟩
    unfold Machine.ofFixed
    dsimp only
    rw [ite_eq_right (by omega)]
    exact fastTwoSum_mult b (m _ _) (m _ _) (by norm_num)

/-- `dd_input_rel`. -/
def DdReading.rel : DdReading → ℚ
  | .exact => 0
  | _ => 1 / 2 ^ 100

/-- **`dd_read`**: an exact input is itself, any other within 2^-100 of what is read. -/
theorem ddRead_spec (b : Build) {x : ℚ} {rd : DdReading} (h : rd.Fits x) : (b.ddRead (x : ℝ) rd).Ok ∧ (b.ddRead (x : ℝ) rd).Ones ∧
    |(b.ddRead (x : ℝ) rd).val - x| ≤ (rd.rel : ℝ) * |(b.ddRead (x : ℝ) rd).hi|
      ∧ |(b.ddRead (x : ℝ) rd).val - x| ≤ 37.5 / 2 ^ 106 * |(x : ℝ)| := by
  -- from the value's relative error to the reading's
  have turn : ∀ {X : DD ℝ}, X.Ok → X.Ones → |X.val - x| ≤ (21.6 + 1.01 * 15.6) / 2 ^ 106 * |(x : ℝ)| →
      X.Ok ∧ X.Ones ∧ |X.val - x| ≤ ((1 / 2 ^ 100 : ℚ) : ℝ) * |X.hi| ∧ |X.val - x| ≤ 37.5 / 2 ^ 106 * |(x : ℝ)| := fun {X} hX hn h => by
    have x₀ := abs_nonneg (x : ℝ)
    refine ⟨hX, hn, ?_, h.trans (by gcongr; norm_num)⟩
    have v := hX.val_le
    have : |(x : ℝ)| ≤ |X.val| + |X.val - x| := by
      calc _ = |X.val - (X.val - x)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [U_val] at v
    push_cast
    norm_num at h this ⊢; linarith [abs_nonneg X.hi]
  have z₁ : b.intDD 0 = ⟨0, 0⟩ := by simp [Machine.intDD, Machine.fastTwoSum, b.rnd_zero]
  cases rd with
  | exact =>
    simp only [DdReading.Fits] at h
    refine ⟨⟨h, isDouble_zero, by simp [Machine.ddRead, mul_nonneg U_pos.le]⟩, ⟨by simp [Machine.ddRead], by simp [Machine.ddRead]⟩, ?_, ?_⟩
    · simp [Machine.ddRead, DD.val, DdReading.rel]
    · simp only [Machine.ddRead, DD.val, add_zero, sub_self, abs_zero]; positivity
  | ratio n d =>
    obtain ⟨d₀, d₁, n₁, e⟩ := h
    have ex : (x : ℝ) = n / d := by rw [e]; push_cast; rfl
    obtain ⟨a₁, a₂⟩ := intDD_spec b (n := |n|) (by rw [abs_abs]; exact n₁.le)
    obtain ⟨c₁, c₂⟩ := intDD_spec b (n := (d : ℤ)) (by rw [Nat.abs_cast]; exact_mod_cast d₁.le)
    have d₂ : (1 : ℝ) ≤ d := by exact_mod_cast d₀
    have d₃ : (d : ℝ) ≤ 2 ^ 256 := by
      have : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast d₁.le
      exact this.trans (by norm_num)
    push_cast at a₂ c₂
    obtain ⟨q₁, qn, q₂⟩ := ratio_near' b (n := |(n : ℝ)|) (d := d) (e := 0) (f := 0) (g := 15.6) a₁ c₁ (by
      by_cases hn : n = 0
      · left; rw [hn]; simp [z₁]
      · right; rw [abs_abs]; exact_mod_cast Int.one_le_abs hn) d₂ d₃ (by rw [a₂]; simp) (by rw [c₂]; simp)
      (by norm_num) (by norm_num) (by norm_num)
    have abs_x : |(|(n : ℝ)| / d)| = |(x : ℝ)| := by rw [ex, abs_div, abs_div, abs_abs]
    rw [abs_x] at q₂
    change (b.ddRead (x : ℝ) (.ratio n d)).Ok ∧ _ ∧ _ ≤ ((1 / 2 ^ 100 : ℚ) : ℝ) * _ ∧ _
    have shape : b.ddRead (x : ℝ) (.ratio n d) = if n < 0 then Machine.ddNeg (b.ddDiv (b.intDD |n|) (b.intDD d))
      else b.ddDiv (b.intDD |n|) (b.intDD d) := rfl
    rw [shape]
    split_ifs with hn
    · refine turn q₁.neg qn.ones.neg ?_
      have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
      have e₁ : (Machine.ddNeg (b.ddDiv (b.intDD |n|) (b.intDD d))).val - x
          = -((b.ddDiv (b.intDD |n|) (b.intDD d)).val - |(n : ℝ)| / d) := by
        rw [ex, abs_of_neg hn']; unfold DD.val Machine.ddNeg; ring
      rw [e₁, abs_neg]; exact q₂
    · refine turn q₁ qn.ones ?_
      have hn' : (0 : ℝ) ≤ n := by exact_mod_cast not_lt.1 hn
      rw [abs_of_nonneg hn', ← ex] at q₂; exact q₂
  | index bits p q j =>
    obtain ⟨p₀, q₀, p₁, q₁, j₁, hb, e⟩ := h
    have ex : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := indexDD_spec b j₁ hb
    obtain ⟨c₁, c₂⟩ := partDD_spec b p
    obtain ⟨d₁, d₂⟩ := partDD_spec b q
    have pr : (1 : ℝ) ≤ p := by exact_mod_cast p₀
    have qr : (1 : ℝ) ≤ q := by exact_mod_cast q₀
    have qb : (q : ℝ) ≤ 2 ^ 256 := by exact_mod_cast q₁.le
    have pb : (p : ℝ) ≤ 2 ^ 256 := by exact_mod_cast p₁.le
    change (b.ddRead (x : ℝ) (.index bits p q j)).Ok ∧ _ ∧ _ ≤ ((1 / 2 ^ 100 : ℚ) : ℝ) * _ ∧ _
    have shape : b.ddRead (x : ℝ) (.index bits p q j) = if Machine.isDyadic p q then
        ⟨b.rnd ((b.indexDD bits j).hi * (p / q)), b.rnd ((b.indexDD bits j).lo * (p / q))⟩
      else if bits ≤ 53 ∧ (b.partDD p).lo = 0 then b.ddDiv (b.twoProd (b.indexDD bits j).hi (b.partDD p).hi) (b.partDD q)
      else b.ddDiv (b.ddMul (b.indexDD bits j) (b.partDD p)) (b.partDD q) := rfl
    rw [shape]
    set I := b.indexDD bits j
    set P := b.partDD p
    set Q := b.partDD q
    split_ifs with hd hs
    · -- a power of two: exact
      obtain ⟨hp, hq⟩ := hd
      have r : (p : ℝ) / q = 2 ^ ((p.log2 : ℤ) - q.log2) := by
        rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
        congr 1 <;> exact_mod_cast (by assumption)
      have lq : q.log2 < 256 := (Nat.log2_lt q₀.ne').2 q₁
      have sc : ∀ {t : ℝ}, IsDouble t → Mult 0 t → b.rnd (t * (p / q)) = t * (p / q) := fun {t} ht mt => by
        rw [r]
        by_cases z : t = 0
        · rw [z, zero_mul, b.rnd_zero]
        · refine b.rnd_eq (ht.mul_zpow_big (P := 0) ?_ (by omega))
          have := mt.le_abs z
          norm_num at this ⊢; linarith
      rw [sc i₁.hi i₂.1, sc i₁.lo i₂.2]
      have rp : 0 < (p : ℝ) / q := by positivity
      refine turn ⟨by rw [← sc i₁.hi i₂.1]; exact b.rnd_double _, by rw [← sc i₁.lo i₂.2]; exact b.rnd_double _, ?_⟩ ?_ ?_
      · change |I.lo * (p / q)| ≤ U * |I.hi * (p / q)|
        rw [abs_mul, abs_mul, ← mul_assoc]; gcongr; exact i₁.small
      · -- 1/2^k is a double as 1 is
        have near := indexDD_nearest b j₁ hb
        have one : ∀ c : ℝ, (c = 1 ∨ c = -1) → |I.lo * (p / q)| ≤ |c - (⟨I.hi * (p / q), I.lo * (p / q)⟩ : DD ℝ).val| := fun c hc => by
          have d : IsDouble (c / (p / q)) := by
            have e : ((1 : ℝ) / (p / q)) = 2 ^ ((q.log2 : ℤ) - p.log2) := by rw [r, one_div, ← zpow_neg]; congr 1; ring
            have lp : p.log2 < 256 := (Nat.log2_lt p₀.ne').2 p₁
            rcases hc with rfl | rfl
            · rw [e]; exact isDouble_zpow (by omega)
            · rw [neg_div, e]; exact (isDouble_zpow (by omega)).neg
          have h := near _ d
          have e : c - (⟨I.hi * (p / q), I.lo * (p / q)⟩ : DD ℝ).val = (c / (p / q) - I.val) * (p / q) := by
            unfold DD.val; rw [sub_mul, div_mul_cancel₀ _ rp.ne']; ring
          rw [e, abs_mul, abs_mul, abs_of_pos rp]; gcongr
        exact ⟨one 1 (.inl rfl), one (-1) (.inr rfl)⟩
      · have e₁ : (⟨I.hi * (p / q), I.lo * (p / q)⟩ : DD ℝ).val - x = (I.val - j) * (p / q) := by
          rw [ex]; unfold DD.val; ring
        have e₂ : |(x : ℝ)| = |(j : ℝ)| * (p / q) := by rw [ex, mul_div_assoc, abs_mul, abs_of_pos rp]
        rw [e₁, e₂, abs_mul, abs_of_pos rp, ← mul_assoc]
        gcongr
        exact i₃.trans (by gcongr; norm_num)
    all_goals
      have jp : j ≠ 0 → (1 : ℝ) ≤ |(j : ℝ) * p| := fun h => by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < p)]
        have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs h
        nlinarith
    · -- the index a double, p at most 53 bits
      have Ih : I.hi = j := by change (b.indexDD bits j).hi = j; unfold Machine.indexDD; rw [ite_eq_left hs.1]
      obtain ⟨t₁, t₂⟩ := twoProd_whole b i₁.hi c₁.hi i₂.1 (partDD_whole b p).1
      have Pv : P.val = P.hi := by unfold DD.val; rw [hs.2, add_zero]
      rw [Pv] at c₂
      obtain ⟨q₁', qn, q₂'⟩ := ratio_near' b (N := b.twoProd I.hi P.hi) (n := (j : ℝ) * p) (d := q) (e := 2) (f := 2) (g := 15.6) t₁ d₁ (by
        by_cases hj : j = 0
        · left
          have : I.hi = 0 := by rw [Ih, hj]; simp
          rw [this]; exact ⟨by rw [hj]; simp, by simp [Machine.twoProd, b.rnd_zero]⟩
        · exact .inr (jp hj)) qr qb (by
        rw [t₂, Ih, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < p)]
        calc _ ≤ |(j : ℝ)| * (2 / 2 ^ 106 * p) := by gcongr
          _ = _ := by ring) d₂ (by norm_num) (by norm_num) (by norm_num)
      rw [← ex] at q₂'
      exact turn q₁' qn.ones q₂'
    · obtain ⟨t₁, t₂⟩ := b.ddMul_err i₁ c₁
      obtain ⟨q₁', qn, q₂'⟩ := ratio_near' b (N := b.ddMul I P) (n := (j : ℝ) * p) (d := q) (e := 13.5) (f := 2) (g := 15.6) t₁ d₁ (by
        by_cases hj : j = 0
        · left
          have : I = ⟨0, 0⟩ := i₄ hj
          refine ⟨by rw [hj]; simp, ?_⟩
          rw [this]
          have pz : ∀ n (y : ℝ), b.prod n 0 y = 0 := fun n y => by unfold Machine.prod; simp [b.rnd_zero]
          simp [Machine.ddMul, Machine.twoProd, Machine.fastTwoSum, pz, b.rnd_zero]
        · exact .inr (jp hj)) qr qb (by
        by_cases hj : j = 0
        · have : I = ⟨0, 0⟩ := i₄ hj
          rw [this, hj]
          have pz : ∀ n (y : ℝ), b.prod n 0 y = 0 := fun n y => by unfold Machine.prod; simp [b.rnd_zero]
          simp [Machine.ddMul, Machine.twoProd, Machine.fastTwoSum, pz, b.rnd_zero, DD.val]
        have one := jp hj
        have hη := η_le_200
        have hη₀ := η_pos
        have J₀ := abs_nonneg (j : ℝ)
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < p)] at one ⊢
        have hU := U_val
        have Iv : |I.val| ≤ 1.000001 * |(j : ℝ)| := by
          have := abs_sub_abs_le_abs_sub I.val (j : ℝ); norm_num at i₃ ⊢; linarith
        have Pv : |P.val| ≤ 1.000001 * p := by
          have := abs_sub_abs_le_abs_sub P.val (p : ℝ)
          rw [abs_of_pos (by linarith : (0 : ℝ) < p)] at this; norm_num at c₂ ⊢; linarith
        have Ih : |I.hi| ≤ 1.000002 * |(j : ℝ)| := by have := i₁.hi_le; rw [hU] at this; linarith [abs_nonneg I.val]
        have Ph : |P.hi| ≤ 1.000002 * p := by have := c₁.hi_le; rw [hU] at this; linarith [abs_nonneg P.val]
        have m₁ := abs_mul_le i₃ Pv
        have m₂ := abs_mul_le (le_refl |(j : ℝ)|) c₂
        have m₃ : |I.hi| * |P.hi| ≤ 1.00001 * (|(j : ℝ)| * p) := by
          calc _ ≤ (1.000002 * |(j : ℝ)|) * (1.000002 * p) := by gcongr
            _ = 1.000004000004 * (|(j : ℝ)| * p) := by ring
            _ ≤ _ := by gcongr; norm_num
        have e₁ : (b.ddMul I P).val - j * p = ((b.ddMul I P).val - I.val * P.val) + (I.val - j) * P.val + j * (P.val - p) := by
          ring
        rw [e₁]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [UU_val] at t₂
        have r₁ : 3.1 / 2 ^ 106 * |(j : ℝ)| * (1.000001 * (p : ℝ)) = 3.1 * 1.000001 / 2 ^ 106 * (|(j : ℝ)| * p) := by ring
        have r₂ : |(j : ℝ)| * (2 / 2 ^ 106 * (p : ℝ)) = 2 / 2 ^ 106 * (|(j : ℝ)| * p) := by ring
        rw [r₁] at m₁
        rw [r₂] at m₂
        generalize |(j : ℝ)| * (p : ℝ) = T at *
        have small : (1 : ℝ) / 2 ^ 200 ≤ 1e-6 / 2 ^ 106 := by norm_num
        linarith only [t₂, m₁, m₂, m₃, hη, hη₀, small, one]) d₂ (by norm_num) (by norm_num) (by norm_num)
      rw [← ex] at q₂'
      exact turn q₁' qn.ones q₂'

theorem ddRead_near (b : Build) {x : ℚ} {rd : DdReading} (h : rd.Fits x) : (b.ddRead (x : ℝ) rd).Ok ∧
    |(b.ddRead (x : ℝ) rd).val - x| ≤ (rd.rel : ℝ) * |(b.ddRead (x : ℝ) rd).hi|
      ∧ |(b.ddRead (x : ℝ) rd).val - x| ≤ 37.5 / 2 ^ 106 * |(x : ℝ)| :=
  have s := ddRead_spec b h
  ⟨s.1, s.2.2⟩

end Libq
