module

public import Libq.Fixed

/-!
# sin and cos store the same result in every build

A call of `math::sin` or `math::cos` (radians) onto an output that the double tier takes and the double-double tier does
not (at most 36 bits for its largest value and its notch together): the tier's kernel, the integer path's precisions, and
no open hypothesis left. The deep step matters: next to a multiple of π the double tier decides results that the
precisions up to the cap cannot.
-/

@[expose] public section

namespace Libq
open Real

/-- How the double tier reads an input: a value that is a double, or index `j` on the notch `p/q`. -/
inductive Reading
  | exact
  | index (p q : ℕ) (j : ℤ)

def Reading.Fits (x : ℚ) : Reading → Prop
  | .exact => IsDouble x
  | .index p q j => 0 < p ∧ 0 < q ∧ p < 2 ^ 64 ∧ q < 2 ^ 64 ∧ x = j * p / q

noncomputable def Reading.double (b : Build) (x : ℚ) : Reading → ℝ
  | .exact => x
  | .index p q j => b.inputDouble p q j

/-- The polynomial sizes and the constants of `trig_k` at the output's target. -/
structure TrigSize where
  NS : ℕ
  NC : ℕ
  Rel : ℝ
  AbsX : ℝ
  hS : 3 ≤ NS ∧ NS ≤ 9
  hC : 3 ≤ NC ∧ NC ≤ 10
  hRel : ((trigRel NS NC : ℚ) : ℝ) ≤ 1.001 * Rel
  hAbsX : 1.2 * 2 ^ (-109 : ℤ) ≤ AbsX

/-- A quarter turn more for cos. -/
def turn (cosine : Bool) : ℤ := if cosine then 1 else 0

/-- `fp_attempt`: the kernel's value and bound, decided on the output. -/
noncomputable def trigAttempt (b : Build) (size : TrigSize) (cosine inRange : Bool) (x : ℚ) (rd : Reading) : Attempt :=
  let x' := rd.double b x
  let v := b.trig size.NS size.NC (turn cosine) x'
  let bound := b.trigBound size.Rel size.AbsX v x'
  .double inRange v (match rd with
    | .exact => bound
    | .index _ _ _ => b.inputBound bound x')

noncomputable def trigFast (b : Build) (o : Out) (size : TrigSize) (cosine inRange : Bool) (x : ℚ) (rd : Reading) :
    Option Stored :=
  ((trigAttempt b size cosine inRange x rd).index b o).bind (o.finish inRange)

/-- The precisions of `evaluate`: the start `W`, two doublings, and the deep step where it goes further. -/
def precisions (W deepExtra : ℕ) : List ℕ :=
  [W, 2 * W, 4 * W] ++ if 4 * W < W + min deepExtra 2048 then [W + min deepExtra 2048] else []

/-- How `quick_slot` applies at a precision: the limbs of the result, and the notch as `fast_notch` split it. -/
structure Quick where
  quick : Bool
  K : ℕ
  Q : ℕ
  shift : ℕ

/-- The call. A `trig_core` of `E` limbs has the deep extra `3·64·E` for sin and `2·64·E` for cos. -/
noncomputable def trigCall (cosine : Bool) (x : ℚ) (Mag E W : ℕ) (quick : ℕ → Quick) : Call where
  y := if cosine then cos x else sin x
  exact := if x = 0 then some (if cosine then 1 else 0) else none
  steps := (precisions W ((if cosine then 2 else 3) * (64 * E))).map fun W =>
    { approx := trigCore Mag (turn cosine) x W, quick := (quick W).quick, K := (quick W).K, Q := (quick W).Q,
      shift := (quick W).shift, refuse := false }

theorem trigCall_y (cosine : Bool) (x : ℚ) (Mag E W : ℕ) (quick : ℕ → Quick) :
    (trigCall cosine x Mag E W quick).y = sin (x + turn cosine * (π / 2)) := by
  cases cosine <;> simp [trigCall, turn, sin_add_pi_div_two]

theorem mem_precisions {W extra : ℕ} (hW : 16 ≤ W) {V : ℕ} (h : V ∈ precisions W extra) : 16 ≤ V := by
  unfold precisions at h
  split_ifs at h <;> simp at h <;> omega

/-- The last precision goes past the double tier's bound of 2^-109. -/
theorem exists_deep {W extra : ℕ} (hW : 16 ≤ W) (he : 128 ≤ extra) : ∃ V ∈ precisions W extra, 112 ≤ V := by
  unfold precisions
  split_ifs with h
  · exact ⟨W + min extra 2048, by simp, by omega⟩
  · exact ⟨4 * W, by simp, by omega⟩

/-- A kernel's result that decides leaves room around the true value, so an interval of the integer path that is narrow
against the bound decides as well. -/
theorem decide_of_fp (b : Build) {o : Out} (ho : o.Small) {v bound y : ℝ} (hv : IsDouble v)
    (hb : 2 ^ (-500 : ℤ) ≤ bound) (hr : U * |v| ≤ bound) (hy : |v - y| ≤ 1.1 * bound) {j : ℤ}
    (hj : b.fpDecide o v bound = some j) {a : Approx} (ha : a.Holds y) (he : a.error ≠ 2 ^ 64 - 1)
    (hn : 2 * a.error * 2 ^ (-a.scale) ≤ 0.15 * bound) : (o.decide a).isSome := by
  have hs : (0 : ℝ) < 2 ^ (-a.scale) := by positivity
  obtain ⟨l₁, l₂⟩ := ha.le
  -- both ends are values that the kernel's result decides too
  have ends : ∀ n : ℤ, |(n : ℝ) * 2 ^ (-a.scale) - y| ≤ 0.15 * bound → o.exactIndex n a.scale = j := fun n h => by
    rw [o.exactIndex_eq]
    refine (b.fpDecide_sound ho hv hb hr ?_ hj).symm
    calc |v - n * 2 ^ (-a.scale)| = |(v - y) - (n * 2 ^ (-a.scale) - y)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith
  have lo := ends (a.value - a.error) (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
  have hi := ends (a.value + a.error) (by push_cast at l₁ l₂ ⊢; rw [abs_le]; constructor <;> nlinarith)
  unfold Out.decide
  rw [lo, hi]
  split_ifs <;> simp_all

theorem orElse_isSome (a : Option ℤ) {b : Option ℤ} (h : b.isSome) : (a <|> b).isSome := by
  cases a with
  | none => exact h
  | some _ => rfl

/-- **sin and cos store the same result in every build.**

For every output grid of a 64-bit notch, input `x` that the tier reads exactly or as an index on a 64-bit notch, and size
of the kernel: whatever the two builds fuse, however they round ties, whether the double tier runs or not, and whether the
result comes from a compile-time table. `fast` is the answer of the tiers before the integer path.

`Mag`, `E` and `W` are the core's magnitude bits, its limbs and the start precision (at least 16 in the code). -/
theorem trig_determinism (cosine : Bool) {o : Out} (ho : o.Small) (size : TrigSize) {inRange : Bool}
    (hr : inRange = true → o.first ≤ o.index (-1) ∧ o.index 1 ≤ o.last)
    {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {rd : Reading} (hrd : rd.Fits x)
    {Mag E W : ℕ} (hMag : 1 ≤ Mag) (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hE : 1 ≤ E) (hW : 16 ≤ W)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (trigCall cosine x Mag E W quick).tableEntry o n = some s)
      ∨ trigFast b o size cosine inRange x rd = some s) (b₁ b₂ : Build) :
    (trigCall cosine x Mag E W quick).result o fast b₁ = (trigCall cosine x Mag E W quick).result o fast b₂ := by
  -- the kernel, in every build
  have kernel : ∀ b : Build, ∃ v bound : ℝ, trigAttempt b size cosine inRange x rd = .double inRange v bound
      ∧ IsDouble v ∧ 2 ^ (-500 : ℤ) ≤ bound ∧ U * |v| ≤ bound
      ∧ |v - sin (x + turn cosine * (π / 2))| ≤ 1.1 * bound ∧ 2 ^ (-109 : ℤ) ≤ bound := fun b => by
    cases rd with
    | exact =>
      exact ⟨_, _, rfl, trig_bound b size.hS size.hC _ hrd (by linarith [show |(x : ℝ)| ≤ 2 ^ 20 from hx]) size.hRel
        size.hAbsX (.inl ⟨rfl, rfl⟩)⟩
    | index p q j =>
      obtain ⟨p₀, q₀, -, q₁, e⟩ := hrd
      have near := inputDouble_err b p₀ q₀ q₁ j
      have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
      rw [← e'] at near
      have small : |b.inputDouble p q j| ≤ 2 ^ 20 + 1 := by
        have : |b.inputDouble p q j| ≤ |(x : ℝ)| + |b.inputDouble p q j - x| := by
          calc _ = |(x : ℝ) + (b.inputDouble p q j - x)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        linarith
      exact ⟨_, _, rfl, trig_bound b size.hS size.hC _ (b.rnd_double _) small size.hRel size.hAbsX
        (.inr ⟨near, rfl⟩)⟩
  have holds : ∀ V, 16 ≤ V → (trigCore Mag (turn cosine) x V).Holds (sin (x + turn cosine * (π / 2))) :=
    fun V hV => trigCore_holds hMag hV _ hx'
  refine determinism (attempts := fun b => [trigAttempt b size cosine inRange x rd])
    ⟨fun b s h => ?_, fun r h => ?_, fun s h => ?_, fun b a h => ?_, fun b a h hj hz => ?_⟩ b₁ b₂
  · -- where an answer comes from
    rcases hf b s h with h | h
    · exact .inl h
    · obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      refine .inr ⟨_, List.mem_singleton.2 rfl, j, h₁, ?_⟩
      obtain ⟨v, bound, e, -⟩ := kernel b
      rw [e]; exact h₂
  · -- x = 0
    unfold trigCall at h ⊢
    dsimp only at h ⊢
    split_ifs at h with h₀ h₁ <;> rw [Option.some.injEq] at h <;> simp [← h, h₀, h₁]
  · -- the cores
    rw [trigCall_y]
    simp only [trigCall, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    exact ⟨holds V (mem_precisions hW hV), hq V⟩
  · -- the kernel's bound
    rw [trigCall_y, List.mem_singleton.1 h]
    obtain ⟨v, bound, e, h₁, h₂, h₃, h₄, -⟩ := kernel b
    rw [e]
    refine ⟨fun hi => ?_, ho, h₁, h₂, h₃, by linarith [lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ (-500 : ℤ)) h₂]⟩
    obtain ⟨r₁, r₂⟩ := hr hi
    exact ⟨r₁.trans (o.index_mono (neg_one_le_sin _)), (o.index_mono (sin_le_one _)).trans r₂⟩
  · -- no guess: the last precision decides
    rw [List.mem_singleton.1 h] at hj
    obtain ⟨v, bound, e, h₁, h₂, h₃, h₄, h₅⟩ := kernel b
    rw [e] at hj
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨V, hV, hV'⟩ := exists_deep (W := W) (extra := (if cosine then 2 else 3) * (64 * E)) hW (by
      split_ifs <;> omega)
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, ?_⟩
    have small : ((trigCore Mag (turn cosine) x V).error = 20 ∨ (trigCore Mag (turn cosine) x V).error = 18)
        ∧ (trigCore Mag (turn cosine) x V).scale = (V + 10 : ℕ) := by
      unfold trigCore; dsimp only
      exact ⟨by split_ifs <;> simp, rfl⟩
    have d := decide_of_fp b ho h₁ h₂ h₃ h₄ hj (holds V (by omega)) (by rcases small.1 with h | h <;> rw [h] <;> norm_num)
      (by
        rw [small.2]
        have err : ((trigCore Mag (turn cosine) x V).error : ℝ) ≤ 20 := by rcases small.1 with h | h <;> rw [h] <;> norm_num
        have scale : (2 : ℝ) ^ (-((V + 10 : ℕ) : ℤ)) ≤ 2 ^ (-122 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e : (2 : ℝ) ^ (-122 : ℤ) * 8192 = 2 ^ (-109 : ℤ) := by norm_num
        calc _ ≤ 2 * 20 * (2 : ℝ) ^ (-122 : ℤ) := by gcongr
          _ ≤ _ := by
            have p : (0 : ℝ) < 2 ^ (-122 : ℤ) := by positivity
            rw [← e] at h₅
            generalize (2 : ℝ) ^ (-122 : ℤ) = t at *
            linarith)
    exact orElse_isSome _ (by simpa using d)

end Libq
