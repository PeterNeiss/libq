module

public import Libq.GaExpPairKernel

/-!
# exp of a multivector in double-double: two parts or more

The sum of the squares, its root `λ` and `1/λ`, and with them `C` and `W`.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## z, from the squares -/

/-- An input: a pair, 0 or far above the subnormal range, within `r·|y'|` of `y`. -/
structure GaPair.Reads (i : GaPair ℝ) (y : ℝ) : Prop where
  ok : i.y.Ok
  far : i.y.hi = 0 ∨ 2 ^ (-200 : ℤ) ≤ |i.y.hi|
  rel : i.r = 0 ∨ 2 ^ (-110 : ℤ) ≤ i.r
  nonneg : 0 ≤ i.r
  small : i.r ≤ 1 / 2 ^ 100
  close : |i.y.val - y| ≤ i.r * |i.y.hi|

/-- What the parts of `y` have to be; `exact` says that every input is a double itself. -/
def PairParts (exact : Bool) (L : List (GaPair ℝ × ℝ)) : Prop :=
  ∀ p ∈ L, p.1.Reads p.2 ∧ (p.1.sq = -1 ∨ p.1.sq = 0 ∨ p.1.sq = 1) ∧ (exact = true → p.1.r = 0 ∧ p.1.y.lo = 0)

/-- `Σ yⱼ²` over the parts whose square is not 0, and `Σ -sqⱼ yⱼ²`. -/
def pairSq (L : List (GaPair ℝ × ℝ)) : ℝ := (L.map fun p => if p.1.sq = 0 then 0 else |p.1.y.hi| ^ 2).sum
def pairZ (L : List (GaPair ℝ × ℝ)) : ℝ := (L.map fun p => -(p.1.sq : ℝ) * p.2 ^ 2).sum

/-- One square, by either of its forms. -/
theorem gaSquare_err (b : Build) {i : GaPair ℝ} {y : ℝ} (h : i.Reads y) {exact : Bool}
    (hx : exact = true → i.r = 0 ∧ i.y.lo = 0) :
    let q := if exact then b.twoProd i.y.hi i.y.hi else b.ddSqr i.y
    (IsDouble q.hi ∧ IsDouble q.lo) ∧ |q.lo| ≤ (1 + 1e-12) * (U * |q.hi|) + 5 * η ∧ |q.hi| ≤ q.hi + 20 * η
      ∧ |q.hi| ≤ (1 + 1e-9) * |i.y.hi| ^ 2 + 10 * η
      ∧ |q.val - y ^ 2| ≤ 6.03 * (U * U * |q.hi|) + 2.01 * (i.r * |q.hi|) + 10 * η := by
  intro q
  have hU := U_val
  have hη := η_pos
  have X₀ := abs_nonneg i.y.hi
  have X₂ : 0 ≤ |i.y.hi| ^ 2 := by positivity
  have XX : i.y.hi * i.y.hi = |i.y.hi| ^ 2 := by rw [sq_abs, sq]
  cases exact with
  | true =>
    obtain ⟨r0, l0⟩ := hx rfl
    obtain ⟨d₁, d₂, e₁, e₂, e₃⟩ := b.twoProd_spec h.ok.hi h.ok.hi
    change IsDouble q.hi at d₁
    change IsDouble q.lo at d₂
    change |q.val - _| ≤ _ at e₁
    change |q.hi - _| ≤ _ at e₂
    change |q.lo| ≤ _ at e₃
    have c := h.close
    rw [r0, zero_mul] at c
    have ye : y = i.y.hi := by
      have := abs_nonpos_iff.1 c
      unfold DD.val at this; rw [l0] at this; linarith
    rw [XX, abs_of_nonneg X₂] at e₂ e₃
    rw [XX] at e₁
    have n₁ := abs_le.1 e₂
    have n₂ : |q.hi| ≤ q.hi + 20 * η := by
      rcases abs_cases q.hi with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> rw [hU] at n₁ <;> linarith [n₁.1]
    have n₃ := le_abs_self q.hi
    rw [hU] at *
    refine ⟨⟨d₁, d₂⟩, ?_, n₂, ?_, ?_⟩
    · linarith [n₁.1]
    · have := abs_right_le (|i.y.hi| ^ 2) q.hi
      rw [abs_sub_comm, abs_of_nonneg X₂] at this
      linarith
    · rw [ye, ← sq_abs i.y.hi, r0]
      have := abs_nonneg q.hi
      linarith
  | false =>
    obtain ⟨o, e⟩ := b.ddSqr_err h.ok
    change q.Ok at o
    change |q.val - _| ≤ _ at e
    rw [show |i.y.hi| * |i.y.hi| = |i.y.hi| ^ 2 by ring] at e
    have xv : |i.y.val - i.y.hi| ≤ U * |i.y.hi| := by
      unfold DD.val; rw [add_sub_cancel_left]; exact h.ok.small
    have xl := h.ok.val_le
    have r₀ := h.nonneg
    have rX : i.r * |i.y.hi| ≤ 1e-9 * |i.y.hi| := by gcongr; exact h.small.trans (by norm_num)
    have s₁ : |i.y.val * i.y.val - |i.y.hi| ^ 2| ≤ 1e-12 * |i.y.hi| ^ 2 := by
      rw [← XX, show i.y.val * i.y.val - i.y.hi * i.y.hi = (i.y.val - i.y.hi) * (i.y.val + i.y.hi) by ring]
      have : |i.y.val + i.y.hi| ≤ 2.01 * |i.y.hi| := (abs_add_le _ _).trans (by rw [hU] at xl; linarith)
      refine (abs_mul_le xv this).trans ?_
      rw [hU]; nlinarith
    have s₂ : |i.y.val * i.y.val - y ^ 2| ≤ 2.0001 * (i.r * |i.y.hi| ^ 2) := by
      rw [show i.y.val * i.y.val - y ^ 2 = (i.y.val - y) * (i.y.val + y) by ring]
      have : |i.y.val + y| ≤ 2.0001 * |i.y.hi| := by
        rw [show i.y.val + y = 2 * i.y.val - (i.y.val - y) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_two]
        have := h.close
        rw [hU] at xl; linarith
      exact (abs_mul_le h.close this).trans_eq (by ring)
    have qv := o.hi_near
    have ql := o.small
    have qa := o.val_le
    have q₀ := abs_nonneg q.hi
    have big := abs_right_le q.val (|i.y.hi| ^ 2)
    have big' := abs_left_le q.val (|i.y.hi| ^ 2)
    rw [abs_of_nonneg X₂] at big big'
    have m := abs_sub_le q.val (i.y.val * i.y.val) (|i.y.hi| ^ 2)
    have m' := abs_sub_le q.val (i.y.val * i.y.val) (y ^ 2)
    have hh := o.hi_le
    rw [hU] at e qv ql qa hh ⊢
    have near : |i.y.hi| ^ 2 ≤ (1 + 1e-9) * |q.hi| + 10 * η := by linarith
    have rr := mul_le_mul_of_nonneg_left near r₀
    have rη : i.r * η ≤ 0.001 * η := by gcongr; exact h.small.trans (by norm_num)
    have rq := mul_nonneg r₀ q₀
    refine ⟨⟨o.hi, o.lo⟩, by linarith, ?_, by linarith, by linarith⟩
    have := (abs_le.1 (m.trans (add_le_add e s₁))).1
    have := (abs_le.1 qv)
    rcases abs_cases q.hi with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at * <;> linarith [this.1, this.2]

/-- The sum's state: `S` and `R` are the exact sums of the squares' sizes and of their input errors. -/
structure SquareFits (s : Option (DD ℝ) × ℝ × ℝ) (n Q z S R : ℝ) : Prop where
  S₀ : 0 ≤ S
  R₀ : 0 ≤ R
  RS : R ≤ 1 / 2 ^ 100 * S
  SQ : S ≤ (1 + 1e-9) * Q + 10 * (n * η)
  ss : |s.2.1 - S| ≤ n * (1.01 * (U * S) + 2 * η)
  sr : |s.2.2 - R| ≤ n * (1.01 * (U * R) + 2 * η)
  hi : IsDouble (s.1.getD ⟨0, 0⟩).hi
  lo : IsDouble (s.1.getD ⟨0, 0⟩).lo
  hiS : |(s.1.getD ⟨0, 0⟩).hi| ≤ S + n * (1.01 * (U * S) + 2 * η)
  loS : |(s.1.getD ⟨0, 0⟩).lo| ≤ n * ((1 + 1e-10) * (U * S) + 8 * η)
  err : |(s.1.getD ⟨0, 0⟩).hi + (s.1.getD ⟨0, 0⟩).lo - z| ≤ (n * (n + 3) / 2 - 1) * ((1 + 1e-9) * (U * U * S))
    + 6.03 * (U * U * S) + 2.01 * R + 40 * (n * η)
  empty : s.1 = none → S = 0 ∧ R = 0
  count : s.1 ≠ none → 1 ≤ n

set_option maxHeartbeats 1000000 in
theorem gaPairSquares_err (b : Build) (exact : Bool) (L : List (GaPair ℝ × ℝ)) (h : PairParts exact L)
    (n : L.length ≤ 64) :
    ∃ S R, SquareFits ((L.map (·.1)).foldl (b.gaSquareStep exact) (none, 0, 0)) L.length (pairSq L) (pairZ L) S R := by
  have hU := U_val
  have hη := η_pos
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨0, 0, ?_⟩
    constructor <;> simp [pairSq, pairZ, isDouble_zero]
  | append_singleton L p ih =>
    have n' : L.length ≤ 63 := by rw [List.length_append, List.length_singleton] at n; omega
    obtain ⟨S, R, f⟩ := ih (fun q hq => h q (by simp [hq])) (by omega)
    obtain ⟨hp, hs, hx⟩ := h p (by simp)
    have sS : pairSq (L ++ [p]) = pairSq L + if p.1.sq = 0 then 0 else |p.1.y.hi| ^ 2 := by simp [pairSq]
    have sZ : pairZ (L ++ [p]) = pairZ L + -(p.1.sq : ℝ) * p.2 ^ 2 := by simp [pairZ]
    have len : ((L ++ [p]).length : ℝ) = L.length + 1 := by simp
    have N₀ : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
    have N₁ : (L.length : ℝ) ≤ 63 := by exact_mod_cast n'
    rw [List.map_append, List.foldl_append, len, sS, sZ]
    set s := (L.map (·.1)).foldl (b.gaSquareStep exact) (none, 0, 0)
    set N : ℝ := (L.length : ℝ)
    obtain ⟨S₀, R₀, RS, SQ, fs, fr, dh, dl, hiS, loS, er, fn, fk⟩ := f
    have NS := mul_nonneg N₀ S₀
    have NR := mul_nonneg N₀ R₀
    have Nη := mul_nonneg N₀ hη.le
    have NNS := mul_nonneg N₀ NS
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold Machine.gaSquareStep
    by_cases z : p.1.sq = 0
    · rw [ite_eq_left z, ite_eq_left z, z]
      simp only [Int.cast_zero, neg_zero, zero_mul, add_zero]
      refine ⟨S, R, S₀, R₀, RS, by linarith only [SQ, hη], ?_, ?_, dh, dl, ?_, ?_, ?_,
        fn, fun _ => by linarith only [N₀]⟩ <;>
        rw [hU] at *
      · linarith only [fs, S₀, hη]
      · linarith only [fr, R₀, hη]
      · linarith only [hiS, S₀, hη]
      · linarith only [loS, S₀, hη]
      · linarith only [er, S₀, hη, NS]
    rw [ite_eq_right z, ite_eq_right z]
    obtain ⟨⟨d₁, d₂⟩, q₁, q₂, q₃, q₄⟩ := gaSquare_err b hp hx
    dsimp only at d₁ d₂ q₁ q₂ q₃ q₄ ⊢
    set q := if exact then b.twoProd p.1.y.hi p.1.y.hi else b.ddSqr p.1.y
    set v := if 0 < p.1.sq then Machine.ddNeg q else q with hv
    -- the signed square
    have vf : (IsDouble v.hi ∧ IsDouble v.lo) ∧ |v.hi| = |q.hi| ∧ |v.lo| = |q.lo|
        ∧ |v.hi + v.lo - -(p.1.sq : ℝ) * p.2 ^ 2| = |q.val - p.2 ^ 2| := by
      rcases hs with e | e | e
      · rw [hv, ite_eq_right (by omega), e]
        refine ⟨⟨d₁, d₂⟩, rfl, rfl, ?_⟩
        congr 1; unfold DD.val; push_cast; ring
      · exact absurd e z
      · rw [hv, ite_eq_left (by omega), e]
        refine ⟨⟨d₁.neg, d₂.neg⟩, abs_neg _, abs_neg _, ?_⟩
        rw [← abs_neg]
        congr 1; unfold Machine.ddNeg DD.val; push_cast; ring
    obtain ⟨⟨v₁, v₂⟩, v₃, v₄, v₅⟩ := vf
    rw [← v₄] at q₁
    rw [← v₅] at q₄
    rw [v₃]
    have a₀ := abs_nonneg q.hi
    set a := |q.hi|
    have r₀ := hp.nonneg
    have ra₀ := mul_nonneg r₀ a₀
    have ra : p.1.r * a ≤ 1 / 2 ^ 100 * a := by gcongr; exact hp.small
    have Na := mul_nonneg N₀ a₀
    have Nra := mul_nonneg N₀ ra₀
    have NNa := mul_nonneg N₀ Na
    have k₁ : N * (S / 2 ^ 53) ≤ 63 * (S / 2 ^ 53) := by gcongr
    have k₂ : N * η ≤ 63 * η := by gcongr
    have k₃ : N * (R / 2 ^ 53) ≤ 63 * (R / 2 ^ 53) := by gcongr
    refine ⟨S + a, R + p.1.r * a, ?_⟩
    -- the two sums of sizes
    have t₁ := b.rnd_err (s.2.1 + a)
    have t₂ : |(if exact then s.2.2 else b.rnd (p.1.r * q.hi + s.2.2)) - (R + p.1.r * a)|
        ≤ (N + 1) * (1.01 * (U * (R + p.1.r * a)) + 2 * η) := by
      cases exact with
      | true =>
        simp only [(hx rfl).1, zero_mul, add_zero, ite_true]
        rw [hU] at *; linarith only [fr, R₀, hη]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have e := b.rnd_err (p.1.r * q.hi + s.2.2)
        have w := mul_le_mul_of_nonneg_left q₂ r₀
        have w' := mul_le_mul_of_nonneg_left (le_abs_self q.hi) r₀
        have rη : p.1.r * η ≤ 1e-9 * η := by gcongr; exact hp.small.trans (by norm_num)
        change p.1.r * a ≤ _ at w
        change _ ≤ p.1.r * a at w'
        rw [hU] at *
        obtain ⟨f₁, f₂⟩ := abs_le.1 fr
        have m : |p.1.r * q.hi + s.2.2| ≤ 1.001 * (R + p.1.r * a) + 128 * η :=
          abs_le.2 ⟨by linarith only [f₁, w, rη, k₂, k₃, R₀, ra₀, hη], by linarith only [f₂, w', k₂, k₃, R₀, ra₀, hη]⟩
        obtain ⟨g₁, g₂⟩ := abs_le.1 e
        exact abs_le.2 ⟨by linarith only [g₁, m, f₁, w, rη, Nra, ra₀, R₀, hη],
          by linarith only [g₂, m, f₂, w', Nra, ra₀, R₀, hη]⟩
    have ssn : |b.rnd (s.2.1 + a) - (S + a)| ≤ (N + 1) * (1.01 * (U * (S + a)) + 2 * η) := by
      rw [hU] at *
      obtain ⟨f₁, f₂⟩ := abs_le.1 fs
      have m : |s.2.1 + a| ≤ 1.001 * (S + a) + 128 * η :=
        abs_le.2 ⟨by linarith only [f₁, k₁, k₂, S₀, a₀, hη], by linarith only [f₂, k₁, k₂, S₀, a₀, hη]⟩
      obtain ⟨g₁, g₂⟩ := abs_le.1 t₁
      exact abs_le.2 ⟨by linarith only [g₁, m, f₁, Na, a₀, S₀, hη], by linarith only [g₂, m, f₂, Na, a₀, S₀, hη]⟩
    have SQ' : S + a ≤ (1 + 1e-9) * (pairSq L + |p.1.y.hi| ^ 2) + 10 * ((N + 1) * η) := by linarith only [SQ, q₃]
    have RS' : R + p.1.r * a ≤ 1 / 2 ^ 100 * (S + a) := by linarith only [RS, ra]
    rcases ho : s.1 with _ | w
    · -- the first square
      obtain ⟨S0, R0⟩ := fn ho
      rw [ho] at er
      simp only [Option.getD_none, zero_add, zero_sub, abs_neg] at er
      have c := abs_sub_le (v.hi + v.lo - -(p.1.sq : ℝ) * p.2 ^ 2) 0 (pairZ L)
      rw [sub_zero, zero_sub, abs_neg, show v.hi + v.lo - -(p.1.sq : ℝ) * p.2 ^ 2 - pairZ L
        = v.hi + v.lo - (pairZ L + -(p.1.sq : ℝ) * p.2 ^ 2) by ring] at c
      refine ⟨by linarith only [S₀, a₀], by linarith only [R₀, ra₀], RS', SQ', ssn, t₂, v₁, v₂, ?_, ?_, ?_, by simp,
        fun _ => by linarith only [N₀]⟩
      · change |v.hi| ≤ _
        rw [v₃, hU]; linarith only [S₀, Na, a₀, NS, Nη, hη]
      · change |v.lo| ≤ _
        rw [hU] at *; linarith only [q₁, S₀, Na, a₀, NS, Nη, hη]
      · change |v.hi + v.lo - _| ≤ _
        rw [S0, R0] at er
        rw [S0, R0, hU] at *
        linarith only [c, er, q₄, NNa, Na, a₀, Nη, hη, ra₀]
    · -- one more
      have N1 : 1 ≤ N := fk (by rw [ho]; simp)
      rw [ho] at dh dl hiS loS er
      simp only [Option.getD_some] at dh dl hiS loS er
      obtain ⟨o, t₃, t₄⟩ := b.twoSum_spec dh v₁
      have ol := o.small
      set t := b.twoSum w.hi v.hi
      have e₁ := b.rnd_err (w.hi + v.hi)
      rw [← t₄] at e₁
      have e₂ := b.rnd_err (t.lo + v.lo)
      have e₃ := b.rnd_err (w.lo + b.rnd (t.lo + v.lo))
      have g₁ := abs_add_le w.hi v.hi
      have g₂ := abs_add_le t.lo v.lo
      have g₃ := abs_add_le w.lo (b.rnd (t.lo + v.lo))
      have g₄ := abs_left_le t.hi (w.hi + v.hi)
      have g₅ := abs_left_le (b.rnd (t.lo + v.lo)) (t.lo + v.lo)
      have g₆ := abs_left_le (b.rnd (w.lo + b.rnd (t.lo + v.lo))) (w.lo + b.rnd (t.lo + v.lo))
      rw [v₃] at g₁
      have Na' : a ≤ N * a := le_mul_of_one_le_left a₀ N1
      have Nη' : η ≤ N * η := le_mul_of_one_le_left hη.le N1
      have Nra' : p.1.r * a ≤ N * (p.1.r * a) := le_mul_of_one_le_left ra₀ N1
      have NNa' : N * a ≤ N * (N * a) := le_mul_of_one_le_left Na N1
      rw [hU] at *
      have h₁ : |t.hi| ≤ S + a + (N + 1) * (1.01 * (1 / 9007199254740992 * (S + a)) + 2 * η) := by
        linarith only [g₄, e₁, g₁, hiS, k₁, k₂, S₀, a₀, hη, Na]
      have h₂ : |t.lo + v.lo| ≤ (1 + 2e-12) * (1 / 9007199254740992 * (S + 2 * a)) + 5.1 * η := by
        linarith only [g₂, ol, g₄, e₁, g₁, hiS, k₁, k₂, S₀, a₀, hη, q₁]
      have h₃ : |w.lo + b.rnd (t.lo + v.lo)| ≤ (N + 1) * ((1 + 1e-10) * (1 / 9007199254740992 * (S + a)) + 8 * η)
          - 1.5 * η
          - 1e-11 * (S + a) / 9007199254740992 := by
        linarith only [g₃, loS, g₅, e₂, h₂, S₀, a₀, hη, Na', Nη]
      have h₄ : (N + 1) * ((1 + 1e-10) * (1 / 9007199254740992 * (S + a)) + 8 * η)
          ≤ 65 * (1 / 9007199254740992 * (S + a)) + 520 * η := by
        have := mul_le_mul_of_nonneg_right N₁ a₀
        linarith only [k₁, k₂, this, S₀, a₀, hη]
      refine ⟨by linarith only [S₀, a₀], by linarith only [R₀, ra₀], RS', SQ', by rw [U_val]; exact ssn,
        by rw [U_val]; exact t₂, o.hi, b.rnd_double _, by rw [U_val]; exact h₁, ?_, ?_, by simp,
        fun _ => by linarith only [N₀]⟩
      · change |b.rnd (w.lo + b.rnd (t.lo + v.lo))| ≤ _
        rw [U_val]; linarith only [g₆, e₃, h₃, h₄, S₀, a₀, hη]
      · change |t.hi + b.rnd (w.lo + b.rnd (t.lo + v.lo)) - _| ≤ _
        have T := t₃
        unfold DD.val at T
        rw [show t.hi + b.rnd (w.lo + b.rnd (t.lo + v.lo)) - (pairZ L + -(p.1.sq : ℝ) * p.2 ^ 2)
          = (b.rnd (w.lo + b.rnd (t.lo + v.lo)) - (w.lo + b.rnd (t.lo + v.lo))) + (b.rnd (t.lo + v.lo) - (t.lo + v.lo))
            + ((w.hi + w.lo - pairZ L) + (v.hi + v.lo - -(p.1.sq : ℝ) * p.2 ^ 2)) by linear_combination T]
        have j := abs_add_three (b.rnd (w.lo + b.rnd (t.lo + v.lo)) - (w.lo + b.rnd (t.lo + v.lo)))
          (b.rnd (t.lo + v.lo) - (t.lo + v.lo)) ((w.hi + w.lo - pairZ L) + (v.hi + v.lo - -(p.1.sq : ℝ) * p.2 ^ 2))
        have j' := abs_add_le (w.hi + w.lo - pairZ L) (v.hi + v.lo - -(p.1.sq : ℝ) * p.2 ^ 2)
        rw [U_val]
        have c₁ : |b.rnd (w.lo + b.rnd (t.lo + v.lo)) - (w.lo + b.rnd (t.lo + v.lo))|
            ≤ (N + 1) * ((1 + 1e-10) * (1 / 9007199254740992 * (1 / 9007199254740992) * (S + a))) + 2 * η := by
          linarith only [e₃, h₃, S₀, a₀, hη, k₂]
        have c₂ : |b.rnd (t.lo + v.lo) - (t.lo + v.lo)|
            ≤ (1 + 2e-12) * (1 / 9007199254740992 * (1 / 9007199254740992) * (S + 2 * a)) + 2 * η := by
          linarith only [e₂, h₂, hη]
        have c₃ := (j.trans (add_le_add (add_le_add c₁ c₂) (j'.trans (add_le_add er q₄))))
        refine c₃.trans ?_
        linarith only [NNa', Na', S₀, a₀, hη, NS, Nη]

/-- What `z` is for the two parts or more: a pair, its bound, and the number. -/
structure ZFitsP (z : DD ℝ) (bz w : ℝ) : Prop where
  ok : z.Ok
  close : |z.val - w| ≤ 1.01 * bz
  low : 2 ^ (-501 : ℤ) ≤ bz
  top : bz ≤ 1 / 2 ^ 50

theorem gaPairZ_exact (b : Build) (exact : Bool) (ys : List (GaPair ℝ)) {z : ℝ} (hz : IsDouble z) :
    ZFitsP (b.gaPairZ exact ys (some z)).1 (b.gaPairZ exact ys (some z)).2 z := by
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  change ZFitsP ⟨z, 0⟩ (1 / 2 ^ 500) z
  rw [tiny_eq]
  refine ⟨DD.Ok.of hz, ?_, zpow_le_zpow_right₀ (by norm_num) (by norm_num), ?_⟩
  · simp only [DD.val, add_zero, sub_self, abs_zero]; positivity
  · calc (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-50 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num

theorem gaPairZ_fits (b : Build) (exact : Bool) (L : List (GaPair ℝ × ℝ)) (h : PairParts exact L) (n : L.length ≤ 64)
    (hS : pairSq L ≤ 2 ^ 40 + 2 ^ 20) :
    ZFitsP (b.gaPairZ exact (L.map (·.1)) none).1 (b.gaPairZ exact (L.map (·.1)) none).2 (pairZ L) := by
  obtain ⟨S, R, f⟩ := gaPairSquares_err b exact L h n
  have hU := U_val
  have hη := η_pos
  have η₁ := η_le_tiny500
  have N₀ : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have N₁ : (L.length : ℝ) ≤ 64 := by exact_mod_cast n
  -- the count of roundings
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((L.length * (L.length + 3) / 2 + 8 : ℕ) : ℝ) := ⟨_, rfl⟩
  have m₁ : (L.length : ℝ) * (L.length + 3) / 2 + 7.5 ≤ m := by
    have : L.length * (L.length + 3) + 15 ≤ 2 * (L.length * (L.length + 3) / 2 + 8) := by omega
    have : ((L.length * (L.length + 3) + 15 : ℕ) : ℝ) ≤ ((2 * (L.length * (L.length + 3) / 2 + 8) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_mul, ← hm] at this
    push_cast at this; linarith
  have m₂ : m ≤ 2152 := by
    have : L.length * (L.length + 3) ≤ 64 * 67 := Nat.mul_le_mul n (by omega)
    have : L.length * (L.length + 3) / 2 + 8 ≤ 2152 := by omega
    rw [hm]; exact_mod_cast this
  have m₀ : 0 ≤ m := by have : 0 ≤ (L.length : ℝ) * (L.length + 3) / 2 := by positivity
                        linarith
  obtain ⟨S₀, R₀, RS, SQ, fs, fr, dh, dl, -, -, er, -, -⟩ := f
  set s := (L.map (·.1)).foldl (b.gaSquareStep exact) (none, 0, 0) with hs
  obtain ⟨o, v, -⟩ := b.twoSum_spec dh dl
  obtain ⟨bz, hbz⟩ : ∃ x, x = b.rnd (b.up 254 (b.rnd (b.prod 255 (m * Machine.uu) s.2.1 + b.prod 256 2 s.2.2))
    + 1 / 2 ^ 500) :=
    ⟨_, rfl⟩
  have e₁ : (b.gaPairZ exact (L.map (·.1)) none).1 = b.twoSum (s.1.getD ⟨0, 0⟩).hi (s.1.getD ⟨0, 0⟩).lo := rfl
  have e₂ : (b.gaPairZ exact (L.map (·.1)) none).2 = bz := by
    rw [hbz, hm, ← List.length_map (f := (·.1)) (as := L)]; rfl
  rw [e₁, e₂]
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have t₁ : (2 : ℝ) ^ (-500 : ℤ) ≤ 1e-30 := by
    calc (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  have uV : (Machine.uu : ℝ) = 1 / 2 ^ 106 := rfl
  have k₁ : (L.length : ℝ) * (S / 2 ^ 53) ≤ 64 * (S / 2 ^ 53) := by gcongr
  have k₂ : (L.length : ℝ) * η ≤ 64 * η := by gcongr
  have k₃ : (L.length : ℝ) * (R / 2 ^ 53) ≤ 64 * (R / 2 ^ 53) := by gcongr
  rw [hU] at fs fr er
  obtain ⟨f₁, f₂⟩ := abs_le.1 fs
  obtain ⟨g₁, g₂⟩ := abs_le.1 fr
  -- ss and sr from both sides, by numbers from 0 up
  have a₁ : (1 - 1e-12) * S - 128 * η ≤ s.2.1 := by linarith only [f₁, k₁, k₂, S₀, hη]
  have a₂ : s.2.1 ≤ 1.001 * S + 128 * η := by linarith only [f₂, k₁, k₂, S₀, hη]
  have a₃ : (1 - 1e-12) * R - 256 * η ≤ s.2.2 := by linarith only [g₁, k₂, k₃, R₀, hη]
  have a₄ : s.2.2 ≤ 1.001 * R + 256 * η := by linarith only [g₂, k₂, k₃, R₀, hη]
  have b₁ : |s.2.1| ≤ 1.001 * S + 128 * η := abs_le.2 ⟨by linarith only [a₁, S₀, hη], a₂⟩
  have b₂ : |s.2.2| ≤ 1.001 * R + 256 * η := abs_le.2 ⟨by linarith only [a₃, R₀, hη], a₄⟩
  have mS := mul_nonneg m₀ S₀
  have mS' : m * S ≤ 2152 * S := by gcongr
  have p₁ := b.prod_err 255 (m * Machine.uu) s.2.1
  have p₂ := b.prod_err 256 2 s.2.2
  have z₁ : |m * Machine.uu * s.2.1| ≤ 1.001 / 2 ^ 106 * (m * S) + η := by
    rw [abs_mul, abs_of_nonneg (by rw [uV]; positivity : 0 ≤ m * Machine.uu), uV]
    calc _ ≤ m * (1 / 2 ^ 106) * (1.001 * S + 128 * η) := by gcongr
      _ = 1.001 / 2 ^ 106 * (m * S) + m * (128 / 2 ^ 106 * η) := by ring
      _ ≤ 1.001 / 2 ^ 106 * (m * S) + 2152 * (128 / 2 ^ 106 * η) := by gcongr
      _ ≤ _ := by linarith only [hη]
  have z₂ : (1 - 1e-12) / 2 ^ 106 * (m * S) - η ≤ m * Machine.uu * s.2.1 := by
    rw [uV]
    calc _ ≤ m * (1 / 2 ^ 106) * ((1 - 1e-12) * S) - 2152 * (128 / 2 ^ 106 * η) := by linarith only [hη]
      _ ≤ m * (1 / 2 ^ 106) * ((1 - 1e-12) * S) - m * (128 / 2 ^ 106 * η) := by gcongr
      _ = m * (1 / 2 ^ 106) * ((1 - 1e-12) * S - 128 * η) := by ring
      _ ≤ _ := by gcongr
  rw [hU] at p₁ p₂
  rw [abs_mul, abs_two] at p₂
  set P₁ := b.prod 255 (m * Machine.uu) s.2.1
  set P₂ := b.prod 256 2 s.2.2
  obtain ⟨p₃, p₄⟩ := abs_le.1 p₁
  obtain ⟨p₅, p₆⟩ := abs_le.1 p₂
  have y₁ : (1 - 1e-11) / 2 ^ 106 * (m * S) + (1 - 1e-11) * 2 * R - 600 * η ≤ P₁ + P₂ := by
    linarith only [p₃, p₅, z₁, z₂, b₂, a₃, mS, R₀, hη]
  have y₂ : P₁ + P₂ ≤ 1.01 / 2 ^ 106 * (m * S) + 2.01 * R + 600 * η := by
    linarith only [p₄, p₆, z₁, le_abs_self (m * Machine.uu * s.2.1), b₂, a₄, mS, R₀, hη]
  have y₃ : |P₁ + P₂| ≤ 1.01 / 2 ^ 106 * (m * S) + 2.01 * R + 600 * η :=
    abs_le.2 ⟨by linarith only [y₁, mS, R₀, hη], y₂⟩
  have x₁ := b.rnd_err (P₁ + P₂)
  rw [hU] at x₁
  set W := b.rnd (P₁ + P₂)
  obtain ⟨x₂, x₃⟩ := abs_le.1 x₁
  have hup : b.up 254 W = b.prod 254 W (1 + 1 / 2 ^ 30) := rfl
  have w₁ := b.prod_err 254 W (1 + 1 / 2 ^ 30)
  rw [← hup, hU, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 30)] at w₁
  have w₀ : |W| ≤ 1.02 / 2 ^ 106 * (m * S) + 2.02 * R + 700 * η :=
    abs_le.2 ⟨by linarith only [x₂, y₁, y₃, mS, R₀, hη], by linarith only [x₃, y₂, y₃, mS, R₀, hη]⟩
  obtain ⟨w₂, w₃⟩ := abs_le.1 w₁
  have u₁ : 1 / 2 ^ 106 * (m * S) + 2 * R - 2000 * η ≤ b.up 254 W := by
    linarith only [w₂, w₀, x₂, y₃, y₁, mS, R₀, hη]
  have u₂ : b.up 254 W ≤ 1.03 / 2 ^ 106 * (m * S) + 2.03 * R + 2000 * η := by
    linarith only [w₃, w₀, x₃, y₃, y₂, mS, R₀, hη]
  have c₁ := b.rnd_err (b.up 254 W + 1 / 2 ^ 500)
  rw [← hbz, hU, tiny_eq] at c₁
  have c₀ : |b.up 254 W + 2 ^ (-500 : ℤ)| ≤ 1.03 / 2 ^ 106 * (m * S) + 2.03 * R + 2 * 2 ^ (-500 : ℤ) :=
    abs_le.2 ⟨by linarith only [u₁, mS, R₀, hη, η₁, t₀], by linarith only [u₂, mS, R₀, hη, η₁, t₀]⟩
  obtain ⟨c₂, c₃⟩ := abs_le.1 c₁
  refine ⟨o, ?_, ?_, ?_⟩
  · rw [v]
    refine er.trans ?_
    have mm : (L.length : ℝ) * (L.length + 3) / 2 * S + 7.5 * S ≤ m * S := by rw [← add_mul]; gcongr
    linarith only [c₂, c₀, u₁, mm, mS, R₀, S₀, hη, η₁, t₀, k₂]
  · have : (2 : ℝ) ^ (-501 : ℤ) = 1 / 2 * 2 ^ (-500 : ℤ) := by
      rw [show (-501 : ℤ) = -1 + -500 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [this]
    linarith only [c₂, c₀, u₁, mS, R₀, hη, η₁, t₀]
  · have S₁ : S ≤ 1.1 * 2 ^ 40 := by linarith only [SQ, hS, k₂, η₁, t₁, hη]
    linarith only [c₃, c₀, u₂, mS', RS, S₁, S₀, hη, η₁, t₁, t₀]

/-! ## A root's move -/

/-- √ and 1/√ of `w` against those of `w'`, at most `e` apart, `e` at most 0.51 of `w'`. -/
theorem root_move {w w' e : ℝ} (hw : 0 < w') (h : |w' - w| ≤ e) (he : e ≤ 0.51 * w') :
    0 < w ∧ |√w' - √w| ≤ e / (2 * (w' - e)) * √w' ∧ |1 / √w' - 1 / √w| ≤ e / (2 * (w' - e)) * (1 / √w') := by
  have e₀ : 0 ≤ e := (abs_nonneg _).trans h
  have d : 0 < w' - e := by linarith
  have w₀ : w' - e ≤ w := by linarith [(abs_le.1 h).2]
  have wp : 0 < w := by linarith
  have S := sqrt_pos.2 hw; have R := sqrt_pos.2 wp
  have sS := sq_sqrt hw.le; have sR := sq_sqrt wp.le
  -- 2(w' − e) is at most each of (√w' + √w)·√w' and (√w' + √w)·√w
  have k₁ : 2 * (w' - e) ≤ (√w' + √w) * √w' := by
    have : w' - e ≤ √w * √w' := by
      rw [← sqrt_mul wp.le]
      refine le_sqrt_of_sq_le ?_
      nlinarith
    nlinarith
  have k₂ : 2 * (w' - e) ≤ (√w' + √w) * √w := by
    have : w' - e ≤ √w' * √w := by
      rw [← sqrt_mul hw.le]
      refine le_sqrt_of_sq_le ?_
      nlinarith
    nlinarith
  have f : |√w' - √w| * (√w' + √w) ≤ e := by
    rw [← abs_of_pos (by linarith : 0 < √w' + √w), ← abs_mul]
    rw [show (√w' - √w) * (√w' + √w) = w' - w by nlinarith]; exact h
  have g₀ := abs_nonneg (√w' - √w)
  refine ⟨wp, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    calc |√w' - √w| * (2 * (w' - e)) ≤ |√w' - √w| * ((√w' + √w) * √w') := by gcongr
      _ = |√w' - √w| * (√w' + √w) * √w' := by ring
      _ ≤ _ := by gcongr
  · have q : 1 / √w' - 1 / √w = -(√w' - √w) / (√w' * √w) := by field_simp; ring
    rw [q, abs_div, abs_neg, abs_of_pos (mul_pos S R), div_mul_div_comm, div_le_div_iff₀ (mul_pos S R) (by positivity)]
    calc |√w' - √w| * (2 * (w' - e) * √w') ≤ |√w' - √w| * ((√w' + √w) * √w * √w') := by gcongr
      _ = |√w' - √w| * (√w' + √w) * (√w' * √w) := by ring
      _ ≤ e * 1 * (√w' * √w) := by rw [mul_one]; gcongr

/-! ## Two parts or more: λ and 1/λ -/

set_option maxHeartbeats 2000000 in
/-- What `shared_dd_values` has for `λ = √w` and `1/λ`, at `z` for `w > 0`, whose size is above twice its bound. -/
theorem pairRoot_fits (b : Build) {z : DD ℝ} {bz w : ℝ} (h : ZFitsP z bz w) (hz : 2 * bz < z.hi)
    (cap : w ≤ 2 ^ 40 + 2 ^ 20) :
    let s := b.sqrtInv z
    let rl := b.rnd (7 * Machine.uu + b.rnd (b.rnd (1 / 2 * bz) / b.rnd (z.hi - bz)))
    let dl := b.rnd (b.rnd (s.1.hi * rl) * Machine.k40)
    let r := b.rnd (b.prod 257 rl Machine.k40 + 32 * Machine.uu)
    0 < w ∧ s.1.Ok ∧ s.2.Ok ∧ (0 ≤ s.1.hi ∧ s.1.hi ≤ √w + 0.01) ∧ (0 ≤ dl ∧ dl ≤ 1e-6)
      ∧ |s.1.val - √w| ≤ 1.06 * dl + 2 * η ∧ (0 ≤ r ∧ r ≤ 0.6) ∧ |s.2.val - 1 / √w| ≤ 1.06 * r * |s.2.hi|
      ∧ |s.2.hi| ≤ 2 ^ (252 : ℤ) := by
  intro s rl dl r
  obtain ⟨oz, c, low, top⟩ := h
  have hU := U_val
  have hη := η_pos
  have t₀ : (0 : ℝ) < 2 ^ (-501 : ℤ) := by positivity
  have η₁ : η ≤ 1e-12 * bz := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by norm_num))
    calc η = 2 ^ (-574 : ℤ) * 2 ^ (-501 : ℤ) := by unfold η; rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 2 ^ (-100 : ℤ) * 2 ^ (-501 : ℤ) := by gcongr <;> norm_num
      _ ≤ _ := by gcongr; norm_num
  have bz₀ : 0 < bz := t₀.trans_le low
  have az₀ : 0 < z.hi := by linarith
  -- z's value
  have zv := oz.val_le; have zh := oz.hi_near
  rw [hU, abs_of_pos az₀] at zv
  have zl := oz.small
  rw [hU, abs_of_pos az₀] at zl
  obtain ⟨l₁, l₂⟩ := abs_le.1 zl
  set V := z.val with hV
  have V₁ : (1 - 1e-12) * z.hi ≤ V := by rw [hV]; unfold DD.val; linarith
  have V₂ : V ≤ (1 + 1e-12) * z.hi := by rw [hV]; unfold DD.val; linarith
  have V₀ : 0 < V := by linarith
  have V₃ : V ≤ 2 ^ 41 := by linarith [(abs_le.1 c).2]
  obtain ⟨o₁, o₂, R₀, n₁, n₂⟩ := sqrtInv_near b oz
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-600 : ℤ) ≤ -501)).trans (by linarith))
    ((by linarith : z.hi ≤ 2 ^ (42 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  change s.1.Ok at o₁
  change s.2.Ok at o₂
  change |s.1.val - _| ≤ _ at n₁
  change |s.2.val - _| ≤ _ at n₂
  obtain ⟨w₀, m₁, m₂⟩ := root_move V₀ c (by linarith)
  set R := √V with hR
  have RR : R * R = V := mul_self_sqrt V₀.le
  -- the relative bound: q, and as rounded
  set D := z.hi - bz with hD
  have D₀ : 0 < D := by rw [hD]; linarith
  have Db : bz ≤ D := by rw [hD]; linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / 2 * bz / D := ⟨_, rfl⟩
  have q₀ : 0 < q := by rw [hq]; positivity
  have δq : 1.01 * bz / (2 * (V - 1.01 * bz)) ≤ 1.03 * q := by
    rw [hq, ← mul_div_assoc, div_le_div_iff₀ (by linarith) D₀, hD]
    nlinarith
  have q₁ : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ D₀]; linarith
  have ηq : η ≤ 1e-9 * (q * (1 / 2 ^ 106)) := by
    have a : bz / 2 ^ 43 ≤ q := by
      rw [hq, div_le_div_iff₀ (by norm_num) D₀]
      have : D ≤ 2 ^ 42 := by rw [hD]; linarith
      nlinarith
    have b' : η * 2 ^ 200 ≤ bz := by
      refine le_trans ?_ low
      calc η * 2 ^ 200 = 2 ^ (-1075 : ℤ) * 2 ^ (200 : ℤ) := by unfold η; norm_cast
        _ = 2 ^ (-875 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : bz / 2 ^ 43 * (1e-9 * (1 / 2 ^ 106)) ≤ q * (1e-9 * (1 / 2 ^ 106)) := by gcongr
    linarith
  obtain ⟨A₀, A₁⟩ := rnd_low b (by positivity : 0 ≤ 1 / 2 * bz)
  have A₂ := (abs_le.1 (b.rnd_err (1 / 2 * bz))).2
  have D₁ := (abs_le.1 (b.rnd_err D)).1
  have D₂ := (abs_le.1 (b.rnd_err D)).2
  rw [hU, abs_of_pos (by positivity)] at A₂ D₁ D₂
  set A := b.rnd (1 / 2 * bz)
  set D' := b.rnd D
  have D₃ : 0 < D' := by linarith
  have g₁ : 0.9999 * q ≤ A / D' := by
    rw [le_div_iff₀ D₃]
    have e : q * D = 1 / 2 * bz := by rw [hq]; field_simp
    have : q * D' ≤ q * (1.00001 * D) := by gcongr; linarith
    nlinarith
  have g₂ : A / D' ≤ 0.501 := by rw [div_le_iff₀ D₃]; linarith
  have g₃ : 0 ≤ A / D' := by positivity
  obtain ⟨Q₀, Q₁⟩ := rnd_low b g₃
  have Q₂ := (abs_le.1 (b.rnd_err (A / D'))).2
  rw [hU, abs_of_nonneg g₃] at Q₂
  set Q := b.rnd (A / D')
  have η₂ : η ≤ 1e-30 := by have := η_tri; norm_num at this ⊢; linarith
  have uV : (Machine.uu : ℝ) = 1 / 2 ^ 106 := rfl
  obtain ⟨L₀, L₁⟩ := rnd_low b (by rw [uV]; positivity : 0 ≤ 7 * Machine.uu + Q)
  have L₂ := (abs_le.1 (b.rnd_err (7 * Machine.uu + Q))).2
  rw [hU, abs_of_nonneg (by rw [uV]; positivity)] at L₂
  change 0 ≤ rl at L₀
  change _ ≤ rl at L₁
  change rl - _ ≤ _ at L₂
  rw [uV] at L₁ L₂
  have ηu : η ≤ 1e-9 * (1 / 2 ^ 106) := by linarith
  have L₃ : 0.999 * (7 / 2 ^ 106 + q) ≤ rl := by linarith only [L₁, Q₁, g₁, ηu, ηq, q₀, hη, q₁]
  have L₄ : rl ≤ 0.51 := by linarith only [L₂, Q₂, g₂, η₂]
  -- λ
  have R₁ : R ≤ 2 ^ 21 := by
    rw [hR]; exact sqrt_le_iff.2 ⟨by norm_num, V₃.trans (by norm_num)⟩
  have R₂ : 2 ^ (-251 : ℤ) ≤ R := by
    rw [hR]
    refine le_sqrt_of_sq_le ?_
    have : ((2 : ℝ) ^ (-251 : ℤ)) ^ 2 = 1 / 2 * 2 ^ (-501 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, show (-251 : ℤ) * ((2 : ℕ) : ℤ) = -1 + -501 by norm_num,
        zpow_add₀ (by norm_num)]; norm_num
    rw [this]; linarith
  have UU₁ : U * U = 1 / 2 ^ 106 := by rw [hU]; norm_num
  rw [UU₁] at n₁ n₂
  have h₁ := o₁.hi_near; have h₂ := o₁.val_le; have h₃ := o₁.hi_le
  have v₁ : (1 - 1e-20) * R ≤ s.1.val ∧ s.1.val ≤ (1 + 1e-20) * R := by
    obtain ⟨x, y⟩ := abs_le.1 n₁
    constructor <;> norm_num at x y ⊢ <;> linarith
  have v₀ : 0 < s.1.val := by linarith [v₁.1]
  rw [hU, abs_of_pos v₀] at h₁ h₃
  obtain ⟨h₄, h₅⟩ := abs_le.1 h₁
  have H₁ : (1 - 1e-12) * R ≤ s.1.hi := by linarith [v₁.1]
  have H₂ : s.1.hi ≤ (1 + 1e-12) * R := by linarith [v₁.2]
  have H₀ : 0 ≤ s.1.hi := by linarith
  have ηR : η ≤ 1e-9 * (s.1.hi * (1 / 2 ^ 106)) := by
    have a : 2 ^ (-252 : ℤ) ≤ s.1.hi := by
      have : (2 : ℝ) ^ (-252 : ℤ) = 1 / 2 * 2 ^ (-251 : ℤ) := by
        rw [show (-252 : ℤ) = -1 + -251 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [this]
      generalize (2 : ℝ) ^ (-251 : ℤ) = P at R₂
      linarith only [R₂, H₁, R₀]
    have b' : η * 2 ^ 200 ≤ s.1.hi := by
      refine le_trans ?_ a
      calc η * 2 ^ 200 = 2 ^ (-1075 : ℤ) * 2 ^ (200 : ℤ) := by unfold η; norm_cast
        _ = 2 ^ (-875 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  -- dl
  have k₀ : (1 : ℝ) ≤ Machine.k40 ∧ (Machine.k40 : ℝ) ≤ 1.0001 := by unfold Machine.k40; norm_num
  have hr₀ := mul_nonneg H₀ L₀
  obtain ⟨d₀, d₁⟩ := rnd_low b hr₀
  have d₂ := (abs_le.1 (b.rnd_err (s.1.hi * rl))).2
  rw [hU, abs_of_nonneg hr₀] at d₂
  have d₃ := mul_le_mul_of_nonneg_left k₀.1 d₀
  have d₄ := mul_le_mul_of_nonneg_left k₀.2 d₀
  have dk₀ : 0 ≤ b.rnd (s.1.hi * rl) * Machine.k40 := by linarith
  obtain ⟨dl₀, d₅⟩ := rnd_low b dk₀
  have d₆ := (abs_le.1 (b.rnd_err (b.rnd (s.1.hi * rl) * Machine.k40))).2
  rw [hU, abs_of_nonneg dk₀] at d₆
  change 0 ≤ dl at dl₀
  change _ ≤ dl at d₅
  change dl - _ ≤ _ at d₆
  have hq₀ : 0 ≤ s.1.hi * q := by positivity
  have hl := mul_le_mul_of_nonneg_left L₃ H₀
  have dlow : 0.998 * (s.1.hi * (7 / 2 ^ 106 + q)) ≤ dl := by linarith only [d₅, d₃, d₁, hl, ηR, hq₀, H₀, hη]
  have root : |s.1.val - √w| ≤ 1.032 * (s.1.hi * (7 / 2 ^ 106 + q)) := by
    have t := abs_sub_le s.1.val R (√w)
    have a : 1.01 * bz / (2 * (V - 1.01 * bz)) * R ≤ 1.03 * q * R := by gcongr
    have a' : q * R ≤ q * (1.0001 * s.1.hi) := by gcongr; linarith
    linarith only [t, n₁, m₁, a, a', H₁, R₀, hq₀, H₀]
  -- dl is small: λ·q is at most λ·bz/z
  have small : s.1.hi * rl ≤ 9e-7 := by
    have a : R * bz ≤ 1e-7 * z.hi := by
      refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
      calc R * bz * (R * bz) = V * (bz * bz) := by rw [← RR]; ring
        _ ≤ 1.001 * z.hi * (1 / 2 * z.hi * (1 / 2 ^ 50)) := by gcongr <;> linarith
        _ ≤ _ := by nlinarith [mul_pos az₀ az₀]
    have a' : R * q ≤ 1e-7 := by
      rw [hq, ← mul_div_assoc, div_le_iff₀ D₀]
      linarith
    have q₂ : rl ≤ 1.01 * (7 / 2 ^ 106 + q) := by
      have : A / D' ≤ 1.0002 * q := by
        rw [div_le_iff₀ D₃]
        have e : q * D = 1 / 2 * bz := by rw [hq]; field_simp
        have : q * (0.99999 * D) ≤ q * D' := by gcongr; linarith
        nlinarith
      linarith only [L₂, Q₂, this, ηu, q₀]
    calc _ ≤ 1.001 * R * (1.01 * (7 / 2 ^ 106 + q)) := by gcongr; linarith
      _ = 1.001 * 1.01 * 7 / 2 ^ 106 * R + 1.001 * 1.01 * (R * q) := by ring
      _ ≤ 1.001 * 1.01 * 7 / 2 ^ 106 * 2 ^ 21 + 1.001 * 1.01 * 1e-7 := by gcongr
      _ ≤ _ := by norm_num
  have dtop : dl ≤ 1e-6 := by linarith only [d₆, d₄, d₂, small, η₂]
  have close : |s.1.val - √w| ≤ 1.06 * dl + 2 * η := by linarith only [root, dlow, hq₀, H₀, hη]
  -- the bound of 1/λ
  have kr₀ : (0 : ℝ) ≤ Machine.k40 := by linarith [k₀.1]
  obtain ⟨e₀, e₁⟩ := prod_low b 257 L₀ kr₀
  have rk₀ := mul_nonneg L₀ kr₀
  have e₂ := (abs_le.1 (b.prod_err 257 rl Machine.k40)).2
  rw [hU, abs_of_nonneg rk₀] at e₂
  have e₃ := mul_le_mul_of_nonneg_left k₀.1 L₀
  have e₄ := mul_le_mul_of_nonneg_left k₀.2 L₀
  have s₀ : 0 ≤ b.prod 257 rl Machine.k40 + 32 * Machine.uu := by rw [uV]; positivity
  obtain ⟨r₀, r₁⟩ := rnd_low b s₀
  have r₂ := (abs_le.1 (b.rnd_err (b.prod 257 rl Machine.k40 + 32 * Machine.uu))).2
  rw [hU, abs_of_nonneg s₀] at r₂
  change 0 ≤ r at r₀
  change _ ≤ r at r₁
  change r - _ ≤ _ at r₂
  rw [uV] at r₁ r₂
  have r₃ : 0.998 * (38 / 2 ^ 106 + q) ≤ r := by linarith only [r₁, e₁, e₃, L₃, ηu, q₀, hη]
  have r₄ : r ≤ 0.6 := by linarith only [r₂, e₂, e₄, L₄, η₂]
  have J₀ : 0 < 1 / R := by positivity
  have Iv := abs_right_le s.2.val (1 / R)
  have Iu := abs_left_le s.2.val (1 / R)
  have Ih := o₂.val_le; have Ih' := o₂.hi_le
  rw [hU] at Ih Ih'
  rw [abs_of_pos J₀] at Iv Iu
  have J₁ : 1 / R ≤ 1.0001 * |s.2.hi| := by
    linarith only [Iv, n₂, Ih, J₀, abs_nonneg s.2.hi]
  have J₂ : |s.2.hi| ≤ 1.0001 * (1 / R) := by
    linarith only [Iu, n₂, Ih', J₀]
  have J₃ : 1 / R ≤ 2 ^ (251 : ℤ) := by
    rw [div_le_iff₀ R₀]
    calc (1 : ℝ) = 2 ^ (251 : ℤ) * 2 ^ (-251 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  have inv : |s.2.val - 1 / √w| ≤ 1.06 * r * |s.2.hi| := by
    have t := abs_sub_le s.2.val (1 / R) (1 / √w)
    have a : 1.01 * bz / (2 * (V - 1.01 * bz)) * (1 / R) ≤ 1.03 * q * (1 / R) := by gcongr
    have b' : (24 * (1 / 2 ^ 106) + 1.03 * q) * (1 / R)
      ≤ (24 * (1 / 2 ^ 106) + 1.03 * q) * (1.0001 * |s.2.hi|) := by gcongr
    have c' : 0.998 * (38 / 2 ^ 106 + q) * |s.2.hi| ≤ r * |s.2.hi| := by gcongr
    have c₁ := abs_nonneg s.2.hi
    have c₂ : 0 ≤ q * |s.2.hi| := by positivity
    linarith only [t, n₂, m₂, a, b', c', c₁, c₂]
  have lam : s.1.hi ≤ √w + 0.01 := by
    linarith only [(abs_le.1 close).2, dtop, η₂, H₁, H₂, v₁.1, R₁]
  refine ⟨w₀, o₁, o₂, ⟨H₀, lam⟩, ⟨dl₀, dtop⟩, close, ⟨r₀, r₄⟩, inv, J₂.trans ?_⟩
  have : (2 : ℝ) ^ (252 : ℤ) = 2 * 2 ^ (251 : ℤ) := by
    rw [show (252 : ℤ) = 1 + 251 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  rw [this]; linarith

/-- C, W and 1/λ of two parts or more. -/
structure ManyFits (v : GaSharedDD ℝ) (e : DD ℝ × ℝ) (w W L : ℝ) : Prop where
  scale : v.E = e.1 ∧ v.bE = e.2
  c : FitsP v.C v.bC v.Cmax (gaCos w)
  s : FitsP v.W v.bW v.Wmax W
  i : v.I.Ok
  r : 0 ≤ v.rL ∧ v.rL ≤ 0.6
  close : |v.I.val - L| ≤ 1.06 * v.rL * |v.I.hi|
  top : |v.I.hi| ≤ 2 ^ (252 : ℤ)
  prod : W * L = gaSin w

theorem gaPairMany_fits (b : Build) (full : Bool) (es : DdExpSize) (ts : DdTrigSize) (e : DD ℝ × ℝ)
    {z : DD ℝ} {bz w : ℝ}
    (h : ZFitsP z bz w) (above : w ≤ 2 ^ 40 + 2 ^ 20) (below : -w ≤ 490001) {v : GaSharedDD ℝ}
    (hv : b.gaPairMany (gaSetOf b full es ts) e z bz = some v) : ∃ W L, ManyFits v e w W L := by
  have bz₀ : 0 < bz := lt_of_lt_of_le (by positivity) h.low
  unfold Machine.gaPairMany at hv
  dsimp only at hv
  split_ifs at hv with c p
  · -- sin and cos
    push Not at c
    rw [abs_of_pos p] at c hv
    obtain ⟨w₀, o₁, o₂, ⟨H₀, H₁⟩, ⟨d₀, -⟩, n₁, r, n₂, t⟩ := pairRoot_fits b h c above
    have S : √w ≤ 2 ^ 20 + 0.5 := sqrt_le_iff.2 ⟨by norm_num, above.trans (by norm_num)⟩
    obtain ⟨f₁, f₂⟩ := gaTrigP_fits b full es ts o₁ (by rw [abs_of_nonneg H₀]; linarith) d₀ n₁
    obtain rfl := Option.some.inj hv
    refine ⟨sin √w, 1 / √w, ⟨rfl, rfl⟩, ?_, f₂, o₂, r, n₂, t, ?_⟩
    · rw [gaCos, ite_eq_left w₀.le]; exact f₁
    · rw [gaSin, ite_eq_right w₀.ne', ite_eq_left w₀]; ring
  · -- sinh and cosh
    push Not at c
    have p' : z.hi < 0 := by
      rcases lt_or_eq_of_le (not_lt.1 p) with q | q
      · exact q
      · rw [q, abs_zero] at c; linarith
    rw [abs_of_neg p'] at c hv
    have h' : ZFitsP (Machine.ddNeg z) bz (-w) := by
      refine ⟨h.ok.neg, ?_, h.low, h.top⟩
      have : (Machine.ddNeg z).val - -w = -(z.val - w) := by unfold Machine.ddNeg DD.val; ring
      rw [this, abs_neg]; exact h.close
    obtain ⟨w₀, o₁, o₂, ⟨H₀, H₁⟩, ⟨d₀, d₁⟩, n₁, r, n₂, t⟩ := pairRoot_fits b h' c (by linarith)
    have S : √(-w) ≤ 700.9 := sqrt_le_iff.2 ⟨by norm_num, below.trans (by norm_num)⟩
    obtain ⟨f₁, f₂⟩ := gaHypP_fits b full es ts o₁ H₀ (by linarith) d₀ d₁ n₁
    obtain rfl := Option.some.inj hv
    refine ⟨sinh √(-w), 1 / √(-w), ⟨rfl, rfl⟩, ?_, f₂, o₂, r, n₂, t, ?_⟩
    · rw [gaCos, ite_eq_right (not_le.2 (neg_pos.1 w₀))]; exact f₁
    · rw [gaSin, ite_eq_right (neg_pos.1 w₀).ne, ite_eq_right (neg_pos.1 w₀).not_gt]; ring

end Libq

end
