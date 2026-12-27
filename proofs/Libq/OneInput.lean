module

public import Libq.Determinism

/-!
# A function of one input on the double tier

What every such function shares: how the tier reads the input, the precisions of the integer path, and that the integer
path decides wherever a kernel's result does, if its interval is narrow against the kernel's bound. `Tiers.lean` adds the
double-double tier.
-/

@[expose] public section

namespace Libq

/-- `input_double` of index `j` on the notch `p/q`, where the value need not be a double. -/
def Machine.inputDouble {α : Type} [Field α] (b : Machine α) (p q : ℕ) (j : ℤ) : α :=
  b.rnd (b.rnd ((j : α) * b.rnd p) / b.rnd q)

/-- Its four roundings. -/
theorem inputDouble_err4 (b : Build) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hq' : q < 2 ^ 64) (j : ℤ) :
    |b.inputDouble p q j - j * p / q| ≤ 4.01 * U * |b.inputDouble p q j| := by
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 66 := by
    have : (1 : ℝ) / 2 ^ 66 = 2 ^ (-66 : ℤ) := by norm_num
    rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hU := U_val
  have pos : ∀ j : ℤ, 0 < j → |b.inputDouble p q j - j * p / q| ≤ 4.01 * U * |b.inputDouble p q j| := fun j hj => by
    have j₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have p₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have q₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have q₂ : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq'.le
    obtain ⟨a₁, a₂⟩ := b.rnd_between (x := p) (by linarith)
    obtain ⟨c₁, c₂⟩ := b.rnd_between (x := q) (by linarith)
    have a₀ : 1 / 2 ≤ b.rnd p := by rw [hU] at a₁; linarith
    have c₀ : 1 / 2 ≤ b.rnd q := by rw [hU] at c₁; linarith
    have m₀ : 1 / 2 ≤ j * b.rnd p := by nlinarith
    obtain ⟨m₁, m₂⟩ := b.rnd_between (x := j * b.rnd p) (by linarith)
    have hjp : (1 : ℝ) ≤ j * p := by nlinarith
    -- the product and the divisor against the exact ones
    have m₃ : j * p * (1 - 2 * U) ≤ b.rnd (j * b.rnd p) := by
      calc j * p * (1 - 2 * U) ≤ j * (p * (1 - U)) * (1 - U) := by rw [hU]; linarith
        _ ≤ j * b.rnd p * (1 - U) := by gcongr; rw [hU]; norm_num
        _ ≤ _ := m₁
    have m₄ : b.rnd (j * b.rnd p) ≤ j * p * (1 + 2.001 * U) := by
      calc _ ≤ j * b.rnd p * (1 + U) := m₂
        _ ≤ j * (p * (1 + U)) * (1 + U) := by gcongr
        _ ≤ _ := by rw [hU]; linarith
    have q₀ : (0 : ℝ) < q := by linarith
    have r₀ : 0 < b.rnd q := by linarith
    set y : ℝ := j * p / q with hy
    have yq : y * q = j * p := by rw [hy]; field_simp
    have y₀ : 1 / 2 ^ 64 ≤ y := by
      rw [hy, div_le_div_iff₀ (by positivity) q₀]; nlinarith
    have d₁ : y * (1 - 3.001 * U) ≤ b.rnd (j * b.rnd p) / b.rnd q := by
      rw [le_div_iff₀ r₀]
      calc y * (1 - 3.001 * U) * b.rnd q ≤ y * (1 - 3.001 * U) * (q * (1 + U)) := by
            gcongr; exact mul_nonneg (by linarith [(by positivity : (0 : ℝ) < 1 / 2 ^ 64)]) (by rw [hU]; norm_num)
        _ = y * q * ((1 - 3.001 * U) * (1 + U)) := by ring
        _ ≤ y * q * (1 - 2 * U) := by rw [yq]; gcongr; rw [hU]; norm_num
        _ ≤ _ := by rw [yq]; exact m₃
    have d₂ : b.rnd (j * b.rnd p) / b.rnd q ≤ y * (1 + 3.002 * U) := by
      rw [div_le_iff₀ r₀]
      calc _ ≤ j * p * (1 + 2.001 * U) := m₄
        _ ≤ y * q * ((1 + 3.002 * U) * (1 - U)) := by rw [yq]; gcongr; rw [hU]; norm_num
        _ = y * (1 + 3.002 * U) * (q * (1 - U)) := by ring
        _ ≤ _ := by gcongr
    have d₀ : (2 : ℝ) ^ (-1022 : ℤ) ≤ b.rnd (j * b.rnd p) / b.rnd q := by
      refine tiny.trans (le_trans ?_ d₁)
      rw [hU]; norm_num at y₀ ⊢; linarith
    obtain ⟨e₁, e₂⟩ := b.rnd_between d₀
    unfold Machine.inputDouble
    generalize b.rnd (j * b.rnd p) / b.rnd q = d at *
    have x₀ : 0 < b.rnd d := by
      have : 0 < d := lt_of_lt_of_le (by positivity) d₀
      rw [hU] at e₁; linarith
    have y₁ : 0 < y := lt_of_lt_of_le (by positivity) y₀
    rw [abs_of_pos x₀, abs_le]
    rw [hU] at *
    norm_num at *
    constructor <;> linarith
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have h := pos (-j) (by omega)
    have e : b.inputDouble p q (-j) = -b.inputDouble p q j := by
      unfold Machine.inputDouble
      push_cast
      rw [neg_mul, b.rnd_neg, neg_div, b.rnd_neg]
    rw [e, abs_neg] at h
    rw [← abs_neg]
    convert h using 2
    push_cast; ring
  · simp [Machine.inputDouble, b.rnd_eq isDouble_zero]
  · exact pos j hj

/-- It is within `input_rel` of the exact value. -/
theorem inputDouble_err (b : Build) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hq' : q < 2 ^ 64) (j : ℤ) :
    |b.inputDouble p q j - j * p / q| ≤ 1 / 2 ^ 50 * |b.inputDouble p q j| :=
  (inputDouble_err4 b hp hq hq' j).trans (by gcongr; rw [U_val]; norm_num)

/-! ## What a decision says about the bound -/

theorem round_err (m : Mode) (x : ℝ) : |x - round m x| ≤ 1 := by
  have h₁ := round_mono m (Int.floor_le x)
  have h₂ := round_mono m (Int.lt_floor_add_one x).le
  have h₃ := round_int m (⌊x⌋ + 1)
  push_cast at h₃
  rw [round_int] at h₁; rw [h₃] at h₂
  have h₁ : ((⌊x⌋ : ℤ) : ℝ) ≤ round m x := by exact_mod_cast h₁
  have h₂ : (round m x : ℝ) ≤ ⌊x⌋ + 1 := by exact_mod_cast h₂
  rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

/-- A bound that decides is below 0.8 of a notch: the whole interval around the value rounds to one index. -/
theorem fpDecide_bound (b : Build) {o : Out} (h : o.Small) {v bound : ℝ} (hv : IsDouble v) (hb : 2 ^ (-500 : ℤ) ≤ bound)
    (hr : U * |v| ≤ bound) {j : ℤ} (hj : b.fpDecide o v bound = some j) : bound * o.factor ≤ 0.8 := by
  have b₀ : 0 < bound := lt_of_lt_of_le (by positivity) hb
  have e₁ := b.fpDecide_sound h hv hb hr (y := v - 5 / 4 * bound) (by rw [sub_sub_cancel, abs_of_pos (by positivity)]) hj
  have e₂ := b.fpDecide_sound h hv hb hr (y := v + 5 / 4 * bound)
    (by rw [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]) hj
  have r₁ := abs_le.1 (round_err o.mode (o.index (v - 5 / 4 * bound)))
  have r₂ := abs_le.1 (round_err o.mode (o.index (v + 5 / 4 * bound)))
  rw [← e₁] at r₁; rw [← e₂] at r₂
  rw [o.index_eq] at r₁ r₂
  linarith [r₁.1, r₂.2]

/-- A rounding to nearest, and a floor, stay within half an integer and one. -/
theorem round_same {m : Mode} (hm : m.isNearest = true ∨ m = .floor) {x y : ℝ} (h : round m x = round m y) : |x - y| ≤ 1 := by
  rcases hm with hm | rfl
  · have half : ∀ x : ℝ, |x - round m x| ≤ 1 / 2 := fun x => by
      have f₁ := Int.floor_le x; have f₂ := Int.lt_floor_add_one x
      cases m <;> simp [Mode.isNearest] at hm <;> simp only [round]
      · split_ifs
        · have := Int.floor_le (x + 1 / 2); have := Int.lt_floor_add_one (x + 1 / 2)
          rw [abs_le]; constructor <;> linarith
        · have := Int.le_ceil (x - 1 / 2); have := Int.ceil_lt_add_one (x - 1 / 2)
          rw [abs_le]; constructor <;> linarith
      · split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
    have a := abs_le.1 (half x); have c := abs_le.1 (half y)
    rw [h] at a
    rw [abs_le]; constructor <;> linarith
  · simp only [round] at h
    have := Int.floor_le x; have := Int.lt_floor_add_one x
    have := Int.floor_le y; have := Int.lt_floor_add_one y
    rw [h] at *
    rw [abs_le]; constructor <;> linarith

/-- More closely: the interval lies within one step of the index, where a directed mode decides as the floor does. -/
theorem fpDecide_bound' (b : Build) {o : Out} (h : o.Small) {v bound : ℝ} (hv : IsDouble v) (hb : 2 ^ (-500 : ℤ) ≤ bound)
    (hr : U * |v| ≤ bound) {j : ℤ} (hj : b.fpDecide o v bound = some j) : bound * o.factor ≤ 0.4 := by
  have b₀ : 0 < bound := lt_of_lt_of_le (by positivity) hb
  have key : ∀ o' : Out, o'.Small → o'.factor = o.factor → (o'.mode.isNearest = true ∨ o'.mode = .floor) →
      (∃ j, b.fpDecide o' v bound = some j) → bound * o.factor ≤ 0.4 := fun o' h' hf hm ⟨j, hj⟩ => by
    have e₁ := b.fpDecide_sound h' hv hb hr (y := v - 5 / 4 * bound) (by rw [sub_sub_cancel, abs_of_pos (by positivity)]) hj
    have e₂ := b.fpDecide_sound h' hv hb hr (y := v + 5 / 4 * bound)
      (by rw [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]) hj
    have s := (abs_le.1 (round_same hm (e₁.symm.trans e₂))).1
    rw [o'.index_eq, o'.index_eq, hf] at s
    linarith
  by_cases hm : o.mode.isNearest = true
  · exact key o h rfl (.inl hm) ⟨j, hj⟩
  · have hm' : o.mode.isNearest = false := by simpa using hm
    refine key { o with mode := .floor } ⟨h.p_lt, h.q_lt⟩ rfl (.inr rfl) ?_
    have f : b.factor { o with mode := .floor } = b.factor o := rfl
    have d : ({ o with mode := .floor } : Out).Dyadic = o.Dyadic := rfl
    unfold Machine.fpDecide at hj ⊢
    simp only [hm', Bool.false_eq_true, ite_false] at hj
    simp only [Mode.isNearest, Bool.false_eq_true, ite_false, f]
    simp only [d]
    split_ifs at hj with h₁ h₂ h₂
    · simp only [ite_eq_left h₁]; exact ⟨_, ite_eq_left h₂⟩
    · simp only [ite_eq_right h₁]; exact ⟨_, ite_eq_left h₂⟩

/-! ## A call -/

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

/-- The double read for `x`, and how near it is. -/
theorem reading_near (b : Build) {x : ℚ} {rd : Reading} (h : rd.Fits x) :
    IsDouble (rd.double b x) ∧ |rd.double b x - x| ≤ 1 / 2 ^ 50 * |rd.double b x| := by
  cases rd with
  | exact => exact ⟨h, by simp only [Reading.double, sub_self, abs_zero]; positivity⟩
  | index p q j =>
    obtain ⟨p₀, q₀, -, q₁, e⟩ := h
    have near := inputDouble_err b p₀ q₀ q₁ j
    rw [show (j * p / q : ℝ) = x by rw [e]; push_cast; rfl] at near
    exact ⟨b.rnd_double _, near⟩

/-- The precisions of `evaluate`: the start `W`, two doublings, and the deep step where it goes further. -/
def precisions (W deepExtra : ℕ) : List ℕ :=
  [W, 2 * W, 4 * W] ++ if 4 * W < W + min deepExtra 2048 then [W + min deepExtra 2048] else []

/-- How `quick_slot` applies at a precision: the limbs of the result, and the notch as `fast_notch` split it. -/
structure Quick where
  quick : Bool
  K : ℕ
  Q : ℕ
  shift : ℕ

/-- The steps of the integer path for a core `run`. -/
def steps (run : ℕ → Approx) (quick : ℕ → Quick) (Ws : List ℕ) : List Step :=
  Ws.map fun W => { approx := run W, quick := (quick W).quick, K := (quick W).K, Q := (quick W).Q,
                    shift := (quick W).shift, refuse := false }

theorem mem_precisions {W extra : ℕ} (hW : 16 ≤ W) {V : ℕ} (h : V ∈ precisions W extra) : 16 ≤ V := by
  unfold precisions at h
  split_ifs at h <;> simp at h <;> omega

theorem mem_precisions_le {W extra : ℕ} (hW : W ≤ 1024) {V : ℕ} (h : V ∈ precisions W extra) : V ≤ 4096 := by
  unfold precisions at h
  split_ifs at h <;> simp at h <;> omega

/-- The last precision: the start and the deep extra at least. -/
theorem exists_deep (W extra : ℕ) : ∃ V ∈ precisions W extra, W + min extra 2048 ≤ V := by
  unfold precisions
  split_ifs with h
  · exact ⟨W + min extra 2048, by simp, le_rfl⟩
  · exact ⟨4 * W, by simp, by omega⟩

/-- A kernel's result that decides leaves room around the true value, 5/4 of its bound from the kernel's, so an interval of
the integer path that fits there decides as well. -/
theorem decide_of_fp' (b : Build) {o : Out} (ho : o.Small) {v bound y : ℝ} (hv : IsDouble v)
    (hb : 2 ^ (-500 : ℤ) ≤ bound) (hr : U * |v| ≤ bound) {j : ℤ}
    (hj : b.fpDecide o v bound = some j) {a : Approx} (ha : a.Holds y) (he : a.error ≠ 2 ^ 64 - 1)
    (hn : |v - y| + 2 * a.error * 2 ^ (-a.scale) ≤ 5 / 4 * bound) : (o.decide a).isSome := by
  obtain ⟨l₁, l₂⟩ := ha.le
  -- both ends are values that the kernel's result decides too
  have ends : ∀ n : ℤ, |(n : ℝ) * 2 ^ (-a.scale) - y| ≤ 2 * a.error * 2 ^ (-a.scale) → o.exactIndex n a.scale = j := fun n h => by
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

theorem decide_of_fp (b : Build) {o : Out} (ho : o.Small) {v bound y : ℝ} (hv : IsDouble v)
    (hb : 2 ^ (-500 : ℤ) ≤ bound) (hr : U * |v| ≤ bound) (hy : |v - y| ≤ 1.2 * bound) {j : ℤ}
    (hj : b.fpDecide o v bound = some j) {a : Approx} (ha : a.Holds y) (he : a.error ≠ 2 ^ 64 - 1)
    (hn : 2 * a.error * 2 ^ (-a.scale) ≤ 0.05 * bound) : (o.decide a).isSome :=
  decide_of_fp' b ho hv hb hr hj ha he (by linarith)

theorem orElse_isSome (a : Option ℤ) {b : Option ℤ} (h : b.isSome) : (a <|> b).isSome := by
  cases a with
  | none => exact h
  | some _ => rfl

/-- What a kernel's proof gives: its value and bound for the true value `y`. -/
structure KernelResult (v bound y : ℝ) : Prop where
  double : IsDouble v
  bound_ge : 2 ^ (-500 : ℤ) ≤ bound
  rel : U * |v| ≤ bound
  close : |v - y| ≤ 1.2 * bound

end Libq
