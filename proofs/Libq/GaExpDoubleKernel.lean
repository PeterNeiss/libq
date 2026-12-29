module

public import Libq.GaExpDouble
public import Libq.OneInput

/-!
# exp of a multivector in double: the kernels

What every step of the double tier shares: rounded bounds, e^a, a product with it, and `C` and `S` by their series.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## Bounds of positive terms, rounded -/

/-- `x'` is the positive term `x` as computed: within `k·10^-9` of it, relatively,
and at least `2^-m` where it is not 0. -/
structure Calc (k : ℝ) (m : ℤ) (x' x : ℝ) : Prop where
  nonneg : 0 ≤ x
  near : |x' - x| ≤ k * 1e-9 * x
  norm : x' = 0 ∨ 2 ^ (-m) ≤ x'

namespace Calc
variable {k j : ℝ} {m n : ℤ} {x' x y' y : ℝ}

theorem pos (h : Calc k m x' x) : 0 ≤ x' := by
  rcases h.norm with e | e
  · exact e.ge
  · exact le_trans (by positivity) e
theorem ge (h : Calc k m x' x) : x * (1 - k * 1e-9) ≤ x' := by linarith [(abs_le.1 h.near).1]
theorem le (h : Calc k m x' x) : x' ≤ x * (1 + k * 1e-9) := by linarith [(abs_le.1 h.near).2]

theorem of_ge (h : 2 ^ (-m) ≤ x) : Calc 0 m x x := ⟨le_trans (by positivity) h, by simp, .inr h⟩
theorem of_mul {c : ℝ} (h : c * 2 ^ (-m) ≤ x) (hc : 1 ≤ c := by norm_num) : Calc 0 m x x :=
  .of_ge ((le_mul_of_one_le_left (by positivity) hc).trans h)
theorem zero (m : ℤ) : Calc 0 m 0 0 := ⟨le_rfl, by simp, .inl rfl⟩

theorem mono (h : Calc k m x' x) (hk : k ≤ j := by norm_num) (hm : m ≤ n := by norm_num) : Calc j n x' x := by
  refine ⟨h.nonneg, h.near.trans ?_, h.norm.imp id fun e => le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) e⟩
  have := h.nonneg
  gcongr

theorem rnd (b : Build) (h : Calc k m x' x) (hk : 0 ≤ k ∧ k ≤ 1000 := by norm_num) (hm : m ≤ 1000 := by norm_num) :
    Calc (k + 1) m (b.rnd x') x := by
  have hU := U_val
  have h₀ := h.nonneg
  rcases h.norm with e | e
  · have := h.ge
    have z : x = 0 := by rw [e] at this; nlinarith [hk.1, hk.2]
    rw [e, b.rnd_eq isDouble_zero, z]; exact ⟨le_rfl, by simp, .inl rfl⟩
  · refine ⟨h₀, ?_, .inr (b.zpow_le_rnd e (by omega))⟩
    have p := h.pos
    have r := b.rnd_err_normal (x := x')
      (by rw [abs_of_nonneg p]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) e)
    rw [abs_of_nonneg p, hU] at r
    have l := h.le
    have : x' ≤ 1.001 * x := by nlinarith [mul_le_mul_of_nonneg_left hk.2 h₀]
    have d : b.rnd x' - x = (b.rnd x' - x') + (x' - x) := by ring
    rw [d]
    refine (abs_add_le _ _).trans ?_
    linarith [h.near]

/-- The product at place `i`. -/
theorem prod (b : Build) (i : ℕ) (h : Calc k m x' x) (h' : Calc j n y' y) (hk : 0 ≤ k ∧ k ≤ 400 := by norm_num)
    (hj : 0 ≤ j ∧ j ≤ 400 := by norm_num) (hm : m + n ≤ 1000 := by norm_num) :
    Calc (k + j + 1) (m + n) (b.prod i x' y') (x * y) ∧ Calc (k + j + 1) (m + n) (b.rnd (x' * y')) (x * y)
      ∧ Calc (k + j + 1) (m + n) (x' * y') (x * y) := by
  have xy := mul_nonneg h.nonneg h'.nonneg
  have e : |x' * y' - x * y| ≤ (k + j + 0.001) * 1e-9 * (x * y) := by
    have d : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by ring
    have y₁ : |y'| ≤ y * (1 + j * 1e-9) := by rw [abs_of_nonneg h'.pos]; exact h'.le
    have x₁ := h.nonneg
    have y₁' := h'.nonneg
    have kj : k * j ≤ 400 * 400 := mul_le_mul hk.2 hj.2 hj.1 (by norm_num)
    calc _ = |(x' - x) * y' + x * (y' - y)| := by rw [d]
      _ ≤ |x' - x| * |y'| + x * |y' - y| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg x₁]
      _ ≤ k * 1e-9 * x * (y * (1 + j * 1e-9)) + x * (j * 1e-9 * y) := by
        have := h.near; have := h'.near
        have : 0 ≤ k * 1e-9 * x := by have := hk.1; positivity
        gcongr
      _ = (k + j) * 1e-9 * (x * y) + k * j * 1e-18 * (x * y) := by ring
      _ ≤ (k + j) * 1e-9 * (x * y) + 400 * 400 * 1e-18 * (x * y) := by gcongr
      _ ≤ _ := by linarith
  have nn : x' * y' = 0 ∨ 2 ^ (-(m + n)) ≤ x' * y' := by
    rcases h.norm with e | e
    · left; rw [e, zero_mul]
    rcases h'.norm with e' | e'
    · left; rw [e', mul_zero]
    right
    rw [neg_add, zpow_add₀ (by norm_num)]
    exact mul_le_mul e e' (by positivity) h.pos
  have c : Calc (k + j + 0.001) (m + n) (x' * y') (x * y) := ⟨xy, e, nn⟩
  have r : Calc (k + j + 1) (m + n) (b.rnd (x' * y')) (x * y) := by
    refine ⟨xy, ?_, (c.rnd b ⟨by linarith [hk.1, hj.1], by linarith [hk.2, hj.2]⟩ hm).norm⟩
    rcases nn with z | e'
    · rw [z, b.rnd_eq isDouble_zero, ← z]; linarith
    · have p := mul_nonneg h.pos h'.pos
      have q := b.rnd_err_normal (x := x' * y')
        (by rw [abs_of_nonneg p]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) e')
      rw [abs_of_nonneg p, U_val] at q
      have : x' * y' ≤ 1.001 * (x * y) := by
        nlinarith [(abs_le.1 e).2, hk.2, hj.2, mul_le_mul_of_nonneg_left (add_le_add hk.2 hj.2) xy]
      have d : b.rnd (x' * y') - x * y = (b.rnd (x' * y') - x' * y') + (x' * y' - x * y) := by ring
      rw [d]
      refine (abs_add_le _ _).trans ?_
      linarith
  refine ⟨?_, r, c.mono (by linarith)⟩
  unfold Machine.prod
  split_ifs
  · exact c.mono (by linarith)
  · exact r

theorem add (h : Calc k m x' x) (h' : Calc j n y' y) :
    Calc (max k j) (max m n) (x' + y') (x + y) := by
  have a := h.mono (j := max k j) (n := max m n) (le_max_left _ _) (le_max_left _ _)
  have c := h'.mono (j := max k j) (n := max m n) (le_max_right _ _) (le_max_right _ _)
  refine ⟨add_nonneg h.nonneg h'.nonneg, ?_, ?_⟩
  · have d : x' + y' - (x + y) = (x' - x) + (y' - y) := by ring
    rw [d]
    refine (abs_add_le _ _).trans ?_
    linarith [a.near, c.near]
  · have p := a.pos; have q := c.pos
    rcases a.norm with e | e
    · rcases c.norm with e' | e'
      · left; rw [e, e', add_zero]
      · right; linarith
    · right; linarith

/-- `up`. -/
theorem up (b : Build) (i : ℕ) (h : Calc k m x' x) (hk : 0 ≤ k ∧ k ≤ 400 := by norm_num)
    (hm : m ≤ 1000 := by norm_num) :
    Calc (k + 2) m (b.up i x') x := by
  have c : Calc 0.94 0 (1 + 1 / 2 ^ 30 : ℝ) 1 := ⟨by norm_num, by norm_num [abs_le], .inr (by norm_num)⟩
  have := (h.prod b i c hk (by norm_num) (by omega)).1
  rw [add_zero, mul_one] at this
  exact this.mono (by linarith) le_rfl
end Calc

/-! ## A value with its bound -/

/-- The value `w` for the true `t`, with its bound `B` and the size `m` that the code takes for it. -/
structure Fits (w B m t : ℝ) : Prop where
  bound : 0 ≤ B
  size : 0 ≤ m
  small : B ≤ 0.1 * m
  close : |w - t| ≤ 1.18 * B
  most : |t| ≤ 1.001 * m + 1.18 * B
  rel : U * |w| ≤ 0.9999 * B

/-- The same once e^a is in; `20η` covers what is below the normal range. -/
structure FitsE (w B m t : ℝ) : Prop where
  bound : 0 ≤ B
  size : 0 ≤ m
  close : |w - t| ≤ 1.195 * B + 20 * η
  most : |t| ≤ 1.01 * m + 2 * B + 20 * η
  rel : U * |w| ≤ 0.99995 * B + 20 * η

theorem Fits.done {w B m t : ℝ} (h : Fits w B m t) : FitsE w B m t := by
  have := h.bound; have := h.size; have := η_pos
  exact ⟨h.bound, h.size, by linarith [h.close], by linarith [h.most], by linarith [h.rel]⟩

/-- e^a and its bound. -/
structure ScaleFits (E bE T : ℝ) : Prop where
  pos : 0 ≤ E
  bound : 0 ≤ bE
  close : |E - T| ≤ 1.17 * bE

theorem scaled_fits {E bE T w B m t v B' M : ℝ} (e : ScaleFits E bE T) (h : Fits w B m t)
    (hv : |v - E * w| ≤ U * |E * w| + η) (B₀ : 0 ≤ B') (M₀ : 0 ≤ M)
    (hB : 0.99999 * (E * B + m * bE + bE * B + U * (E * m)) - 10 * η ≤ B') (hM : 0.999999 * (E * m) - 3 * η ≤ M) :
    FitsE v B' M (T * t) := by
  have hU := U_val
  have hη := η_pos
  obtain ⟨b₀, m₀, sm, c, mo, re⟩ := h
  obtain ⟨E₀, bE₀, ec⟩ := e
  have P₀ := mul_nonneg E₀ b₀
  have Q₀ := mul_nonneg m₀ bE₀
  have R₀ := mul_nonneg bE₀ b₀
  have S₀ := mul_nonneg E₀ m₀
  have R₁ : bE * B ≤ 0.1 * (m * bE) := by nlinarith
  have w₁ : |w| ≤ 1.001 * m + 2.36 * B := by have := abs_left_le w t; linarith
  have a₁ : |E * w| = E * |w| := by rw [abs_mul, abs_of_nonneg E₀]
  have a₂ : E * |w| ≤ 1.001 * (E * m) + 2.36 * (E * B) := by nlinarith
  have a₃ : |E * (w - t)| ≤ 1.18 * (E * B) := by rw [abs_mul, abs_of_nonneg E₀]; nlinarith
  have a₄ : |(E - T) * t| ≤ 1.17 * bE * (1.001 * m + 1.18 * B) := abs_mul_le ec mo
  have a₅ : E * (U * |w|) ≤ 0.9999 * (E * B) := by nlinarith
  have a₆ : |T * t| ≤ |E * t| + |(E - T) * t| := by
    rw [show T * t = E * t - (E - T) * t by ring]; exact abs_sub _ _
  have a₇ : |E * t| ≤ 1.001 * (E * m) + 1.18 * (E * B) := by rw [abs_mul, abs_of_nonneg E₀]; nlinarith
  rw [a₁] at hv
  rw [hU] at hv hB re a₅
  refine ⟨B₀, M₀, ?_, ?_, ?_⟩
  · rw [show v - T * t = (v - E * w) + E * (w - t) + (E - T) * t by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  · linarith
  · rw [hU]
    have : |v| ≤ E * |w| + |v - E * w| := by have := abs_left_le v (E * w); rwa [a₁] at this
    linarith

theorem η_le_tiny500 : η ≤ 1e-12 * 2 ^ (-500 : ℤ) := by
  have : (2 : ℝ) ^ (-564 : ℤ) = 2 ^ (-500 : ℤ) * 2 ^ (-64 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have h := Build.η_le
  rw [this] at h
  have p : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have q : (2 : ℝ) ^ (-64 : ℤ) ≤ 1e-9 := by norm_num
  generalize (2 : ℝ) ^ (-500 : ℤ) = P at *
  generalize (2 : ℝ) ^ (-64 : ℤ) = Q at *
  nlinarith
theorem rnd_low (b : Build) {x : ℝ} (h : 0 ≤ x) : 0 ≤ b.rnd x ∧ (1 - 1e-9) * x - η ≤ b.rnd x := by
  have := (abs_le.1 (b.rnd_err x)).1
  rw [abs_of_nonneg h, U_val] at this
  exact ⟨b.rnd_nonneg h, by linarith⟩
theorem prod_low (b : Build) (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ b.prod n x y ∧ (1 - 1e-9) * (x * y) - η ≤ b.prod n x y := by
  have h := mul_nonneg hx hy
  have := (abs_le.1 (b.prod_err n x y)).1
  rw [abs_of_nonneg h, U_val] at this
  exact ⟨b.prod_nonneg n h, by linarith⟩
theorem one_u (b : Build) : 0.99999999 ≤ b.rnd (1 + Machine.uC) ∧ b.rnd (1 + Machine.uC) ≤ 1.00000001 := by
  have := abs_le.1 (b.rnd_err (1 + Machine.uC))
  have t := η_tri
  rw [abs_of_nonneg (by unfold Machine.uC; norm_num), U_val] at this
  unfold Machine.uC at *
  norm_num at this t ⊢
  constructor <;> linarith [this.1, this.2]

theorem scale_one : ScaleFits 1 0 1 := ⟨by norm_num, le_rfl, by simp⟩

/-- `fp_pass`'s last step: the bound that a part is decided with. -/
theorem kernel_of_fits (b : Build) {v B y : ℝ} (d : IsDouble v) (B₀ : 0 ≤ B) (c : |v - y| ≤ 1.196 * B + 2 ^ (-600 : ℤ))
    (r : U * |v| ≤ 0.99996 * B + 2 ^ (-600 : ℤ)) : KernelResult v (b.gaFinal B) y := by
  have hU := U_val
  have hη := η_pos
  have t := Build.η_le_500
  have t' : (2 : ℝ) ^ (-600 : ℤ) = 2 ^ (-500 : ℤ) * 2 ^ (-100 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have t₁ : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 1000 := by norm_num
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have t₂ : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 1000 * 2 ^ (-500 : ℤ) := by rw [t']; nlinarith
  unfold Machine.gaFinal Machine.up Machine.tinyC
  rw [tiny_eq]
  have p := (abs_le.1 (b.prod_err 248 B (1 + 1 / 2 ^ 30))).1
  have p₁ : 0 ≤ B * (1 + 1 / 2 ^ 30 : ℝ) := by positivity
  have p₀ := b.prod_nonneg 248 p₁
  rw [abs_of_nonneg p₁] at p
  have q := (abs_le.1 (b.rnd_err (b.prod 248 B (1 + 1 / 2 ^ 30) + 2 ^ (-500 : ℤ)))).1
  rw [abs_of_nonneg (by positivity)] at q
  rw [hU] at p q
  exact ⟨d, b.zpow_le_rnd (by linarith), by linarith, by linarith⟩

/-- **`times_e`**. -/
theorem gaTimesE_kernel (b : Build) {v : GaShared ℝ} {T w B m t : ℝ} (e : ScaleFits v.E v.bE T) (d : IsDouble w)
    (h : Fits w B m t) {scaled : Bool} (hs : scaled = false → T = 1)
    (hs' : scaled = true → 2 ^ (-500 : ℤ) ≤ v.bE) :
    let r := b.gaTimesE scaled v w B m
    KernelResult r.1 (b.gaFinal r.2) (T * t) := by
  intro r
  have hU := U_val
  have hη := η_pos
  have t₂ : 1000 * η ≤ 2 ^ (-600 : ℤ) := by
    calc 1000 * η ≤ 2 ^ (10 : ℤ) * 2 ^ (-1075 : ℤ) := by unfold η; gcongr; norm_num
      _ = 2 ^ (-1065 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  cases scaled with
  | false =>
    have := h.done
    rw [hs rfl, one_mul]
    exact kernel_of_fits b d h.bound (by have := this.close; have := h.bound; change |w - t| ≤ 1.196 * B + _; linarith)
      (by have := this.rel; have := h.bound; change U * |w| ≤ 0.99996 * B + _; linarith)
  | true =>
    have E₀ := e.pos; have b₀ := h.bound; have m₀ := h.size; have bE₀ := e.bound
    have low : 0 ≤ r.2 ∧ 0.99999 * (v.E * B + m * v.bE + v.bE * B + U * (v.E * m)) - 10 * η ≤ r.2 := by
      change 0 ≤ b.rnd _ ∧ _ ≤ b.rnd _
      rw [abs_of_nonneg E₀]
      have uU : (Machine.uC : ℝ) = U := by rw [Machine.uC, hU]; norm_num
      have x₁ := mul_nonneg E₀ b₀
      have x₂ := mul_nonneg m₀ bE₀
      have x₃ := mul_nonneg bE₀ b₀
      have x₄ := mul_nonneg E₀ m₀
      have u₀ : (0 : ℝ) ≤ Machine.uC := by rw [uU]; exact U_pos.le
      have ou := one_u b
      obtain ⟨p₁, q₁⟩ := prod_low b 238 E₀ b₀
      obtain ⟨p₂, q₂⟩ := prod_low b 239 m₀ bE₀
      obtain ⟨p₃, q₃⟩ := prod_low b 240 bE₀ b₀
      obtain ⟨p₄, q₄⟩ := rnd_low b (mul_nonneg u₀ E₀)
      obtain ⟨p₅, q₅⟩ := rnd_low b (mul_nonneg p₄ m₀)
      obtain ⟨p₆, q₆⟩ := prod_low b 241 p₅ (by linarith [ou.1] : 0 ≤ b.rnd (1 + Machine.uC))
      obtain ⟨p₇, q₇⟩ := rnd_low b (add_nonneg p₁ p₂)
      obtain ⟨p₈, q₈⟩ := rnd_low b (add_nonneg p₇ p₃)
      obtain ⟨p₉, q₉⟩ := rnd_low b (add_nonneg p₈ p₆)
      have m₁ := mul_le_mul_of_nonneg_right q₄ m₀
      have m₂ := mul_le_mul_of_nonneg_left ou.1 p₅
      have m₃ : 1000000 * η * m ≤ m * v.bE := by
        have := hs' rfl
        have := Build.η_le
        have : (1000000 : ℝ) * η ≤ v.bE := by
          have : (1000 : ℝ) * 2 ^ (-564 : ℤ) ≤ 2 ^ (-500 : ℤ) := by
            calc (1000 : ℝ) * 2 ^ (-564 : ℤ) ≤ 2 ^ (10 : ℤ) * 2 ^ (-564 : ℤ) := by gcongr; norm_num
              _ = 2 ^ (-554 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
              _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          linarith
        nlinarith
      rw [uU] at *
      have x₄' := mul_nonneg U_pos.le x₄
      refine ⟨p₉, ?_⟩
      clear hU
      linarith
    have M₀ : 0 ≤ v.E * m := mul_nonneg E₀ m₀
    have f := scaled_fits e h (v := r.1) (B' := r.2) (M := v.E * m) (b.rnd_err _) low.1 M₀ low.2 (by linarith)
    exact kernel_of_fits b (b.rnd_double _) low.1 (by linarith [f.close, low.1]) (by linarith [f.rel, low.1])

/-! ## The sizes, and e^a -/

/-- What the theorems use of the sizes, in ℝ. -/
structure GaSizes.Good (k : GaSizes ℝ) : Prop where
  E : 4 ≤ k.E ∧ k.E ≤ 13
  S : 3 ≤ k.S ∧ k.S ≤ 9
  C : 3 ≤ k.C ∧ k.C ≤ 10
  Ss : 2 ≤ k.Ss ∧ k.Ss ≤ 10
  Cs : 2 ≤ k.Cs ∧ k.Cs ≤ 10
  relE : ((expRel k.E : ℚ) : ℝ) ≤ 1.001 * k.relE ∧ k.relE ≤ 1 / 1000
  relT : ((trigRel k.S k.C : ℚ) : ℝ) ≤ 1.001 * k.relT ∧ k.relT ≤ 1 / 1000
  absX : 1.2 * 2 ^ (-109 : ℤ) ≤ k.absX ∧ k.absX ≤ 1 / 2 ^ 100
  errC : ((cSmall k.Cs : ℚ) : ℝ) ≤ 1.001 * k.errC ∧ k.errC ≤ 1 / 1000
  errS : ((sSmall k.Ss : ℚ) : ℝ) ≤ 1.001 * k.errS ∧ k.errS ≤ 1 / 1000
  lowE : 1.4 * U ≤ k.relE
  lowT : 1.4 * U ≤ k.relT
  lowC : 1.14 * U ≤ k.errC
  lowS : 1.05 * U ≤ k.errS

def GaSizes.real (k : GaSizes ℚ) : GaSizes ℝ := ⟨k.E, k.S, k.C, k.Ss, k.Cs, k.relE, k.relT, k.absX, k.errC, k.errS⟩

theorem small_low : ∀ n ∈ Finset.Icc 2 10, 1.145 * u ≤ cSmall n ∧ 1.055 * u ≤ sSmall n := by decide +kernel

theorem trigRel_low {NS : ℕ} (hS : 3 ≤ NS ∧ NS ≤ 9) (NC : ℕ) : 2 * u ≤ trigRel NS NC := by
  refine le_trans ?_ (le_max_left _ _)
  have h₂ := (sinPolyErr_le hS.1 hS.2).1
  have h₃ : (0 : ℚ) < sinMin ∧ sinMin ≤ 1 := by constructor <;> decide +kernel
  have h₄ : (0 : ℚ) < u := by unfold u; norm_num
  have h₅ : u ≤ u / sinMin := by rw [le_div_iff₀ h₃.1]; nlinarith
  have := div_nonneg h₂ h₃.1.le
  linarith

theorem GaSizes.good {k : GaSizes ℚ} (h : k.Ok = true) : k.real.Good := by
  unfold GaSizes.Ok at h
  simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅, b₆, -, -, -, -, c₁, c₂, c₃, c₄, c₅⟩ := h
  have up {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := Rat.cast_le.2 h
  have l₁ := up (expRel_facts a₁ a₂).2.1
  have l₂ := up (trigRel_low ⟨a₃, a₄⟩ k.C)
  obtain ⟨l₃, -⟩ := small_low k.Cs (Finset.mem_Icc.2 ⟨a₉, b₁⟩)
  obtain ⟨-, l₄⟩ := small_low k.Ss (Finset.mem_Icc.2 ⟨a₇, a₈⟩)
  replace l₃ := up l₃; replace l₄ := up l₄
  replace b₂ := up b₂; replace b₃ := up b₃; replace b₄ := up b₄; replace b₅ := up b₅; replace b₆ := up b₆
  replace c₁ := up c₁; replace c₂ := up c₂; replace c₃ := up c₃; replace c₄ := up c₄; replace c₅ := up c₅
  push_cast at l₁ l₂ l₃ l₄ b₂ b₃ b₄ b₅ b₆ c₁ c₂ c₃ c₄ c₅
  rw [u_cast] at l₁ l₂ l₃ l₄
  have u₀ := U_pos
  refine ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, ⟨a₅, a₆⟩, ⟨a₇, a₈⟩, ⟨a₉, b₁⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [GaSizes.real] <;> norm_num at * <;> linarith

/-- e^a in double, with the bound that the code computes, at the double `a'` within `r·|a'|` of `a`. -/
theorem gaScaleD_err (b : Build) {k : GaSizes ℝ} (hE : 4 ≤ k.E ∧ k.E ≤ 13)
    (hr : ((expRel k.E : ℚ) : ℝ) ≤ 1.001 * k.relE)
    (hl : 0 ≤ k.relE) {a a' r : ℝ} (ha : IsDouble a') (ha' : |a'| ≤ 701) (r₀ : 0 ≤ r ∧ r ≤ 1 / 2 ^ 50)
    (h : |a' - a| ≤ r * |a'|) :
    let e := b.gaScaleD k (some (a', r))
    ScaleFits e.1 e.2 (exp a) ∧ 2 ^ (-500 : ℤ) ≤ e.2 := by
  intro e
  obtain ⟨x₁, x₂, x₃⟩ := expValue_err b hE.1 hE.2 ha (ha'.trans (by norm_num))
  change |e.1 - _| ≤ _ * e.1 + _ at x₁
  change 0 ≤ e.1 at x₂
  change _ ≤ 1.001 * e.1 + _ at x₃
  have hη := η_pos
  have t := Build.η_le_500
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have a₀ := abs_nonneg a'
  have X₀ : 0 ≤ r * |a'| := mul_nonneg r₀.1 a₀
  have X₁ : r * |a'| ≤ 1 / 1000 := by nlinarith [r₀.2]
  have m : |exp a' - exp a| ≤ exp a' * (1.001 * (r * |a'|)) := by
    have e : exp a' - exp a = -(exp a' * (exp (a - a') - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
    have := abs_exp_sub_one_le (d := a - a') (by rw [abs_sub_comm]; exact h.trans X₁)
    rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
    gcongr; exact this.trans (by rw [abs_sub_comm]; gcongr)
  -- the bound as computed
  have E' : e.2 = b.rnd (b.up 200 (b.rnd (b.rnd (b.prod 201 k.relE e.1 + 1 / 2 ^ 500)
    + b.prod 202 (b.rnd (e.1 * |a'|)) r))) := rfl
  rw [tiny_eq] at E'
  obtain ⟨p₁, q₁⟩ := prod_low b 201 hl x₂
  obtain ⟨p₂, q₂⟩ := rnd_low b (add_nonneg p₁ t₀.le)
  obtain ⟨p₃, q₃⟩ := rnd_low b (mul_nonneg x₂ a₀)
  obtain ⟨p₄, q₄⟩ := prod_low b 202 p₃ r₀.1
  obtain ⟨p₅, q₅⟩ := rnd_low b (add_nonneg p₂ p₄)
  obtain ⟨p₆, q₆⟩ := prod_low b 200 p₅ (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 30)
  have E₂ := b.zpow_le_rnd (e := -500) (x := b.prod 201 k.relE e.1 + 2 ^ (-500 : ℤ)) (by linarith)
  have E₃ := b.rnd_mono (x := b.rnd (b.prod 201 k.relE e.1 + 2 ^ (-500 : ℤ)))
    (y := b.rnd (b.prod 201 k.relE e.1 + 2 ^ (-500 : ℤ)) + b.prod 202 (b.rnd (e.1 * |a'|)) r) (by linarith)
  rw [b.rnd_eq (b.rnd_double _)] at E₃
  set S := b.rnd (b.rnd (b.prod 201 k.relE e.1 + 2 ^ (-500 : ℤ)) + b.prod 202 (b.rnd (e.1 * |a'|)) r)
  have E₄ : 2 ^ (-500 : ℤ) ≤ b.up 200 S := by
    have g : 2 ^ (-500 : ℤ) ≤ S := E₂.trans E₃
    have w := (abs_le.1 (b.prod_err 200 S (1 + 1 / 2 ^ 30))).1
    have w' := η_le_tiny500
    rw [abs_of_nonneg (by positivity), U_val] at w
    unfold Machine.up at *
    linarith
  obtain ⟨-, q₇⟩ := rnd_low b (t₀.le.trans E₄)
  have big : 2 ^ (-500 : ℤ) ≤ e.2 := by rw [E']; exact b.zpow_le_rnd E₄
  refine ⟨⟨x₂, t₀.le.trans big, ?_⟩, big⟩
  unfold Machine.up at *
  have Rv : 1.16 * ((expRel k.E : ℚ) : ℝ) * e.1 ≤ 1.1612 * (k.relE * e.1) := by
    calc _ ≤ 1.16 * (1.001 * k.relE) * e.1 := by gcongr
      _ ≤ _ := by have : 0 ≤ k.relE * e.1 := mul_nonneg hl x₂
                  linarith
  have M₁ : exp a' * (1.001 * (r * |a'|)) ≤ 1.0021 * (e.1 * (r * |a'|)) + 4 * η := by
    have : exp a' * (1.001 * (r * |a'|)) ≤ (1.001 * e.1 + 4 * η) * (1.001 * (r * |a'|)) := by gcongr
    have : 4 * η * (r * |a'|) ≤ 4 * η * (1 / 1000) := by gcongr
    have : 0 ≤ e.1 * (r * |a'|) := mul_nonneg x₂ X₀
    linarith
  have M₂ := mul_le_mul_of_nonneg_right q₃ r₀.1
  have M₃ : η * r ≤ η := by nlinarith [r₀.2]
  have M₄ : e.1 * |a'| * r = e.1 * (r * |a'|) := by ring
  have M₅ : 0 ≤ e.1 * (r * |a'|) := mul_nonneg x₂ X₀
  have M₆ : 0 ≤ k.relE * e.1 := mul_nonneg hl x₂
  have low : 0.9999 * (k.relE * e.1 + 2 ^ (-500 : ℤ) + e.1 * (r * |a'|)) - 10 * η ≤ e.2 := by
    rw [E']; linarith
  rw [show e.1 - exp a = (e.1 - exp a') + (exp a' - exp a) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## A blade's part, for two parts or more -/

/-- A blade's part from `p = e^a S`: the product with the double read for the input `y`. -/
theorem blade_kernel (b : Build) {p B m t y : ℝ} {i : GaInput ℝ} (h : FitsE p B m t) (hy : |i.y| ≤ 2 ^ 21)
    (hr : 0 ≤ i.r ∧ i.r ≤ 1 / 2 ^ 50) (hi : |i.y - y| ≤ i.r * |i.y|) {bp : ℝ} (hb : 0 ≤ bp)
    (hb' : 0.99999 * B - 2 * η ≤ bp) :
    KernelResult (b.rnd (p * i.y)) (b.gaFinal (b.rnd (|i.y| * b.rnd (bp + b.prod 247
      (b.rnd (b.rnd (Machine.uC + i.r) * m))
      (b.rnd (1 + Machine.uC)))))) (t * y) := by
  obtain ⟨B₀, m₀, c, mo, re⟩ := h
  have hU := U_val
  have hη := η_pos
  have uU : (Machine.uC : ℝ) = U := by rw [Machine.uC, hU]; norm_num
  have u₀ : (0 : ℝ) ≤ Machine.uC := by rw [uU]; exact U_pos.le
  have t₂ : 2 ^ 40 * η ≤ 2 ^ (-600 : ℤ) := by
    calc 2 ^ 40 * η = 2 ^ (40 : ℤ) * 2 ^ (-1075 : ℤ) := by unfold η; norm_cast
      _ = 2 ^ (-1035 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ou := one_u b
  have ay := abs_nonneg i.y
  obtain ⟨p₁, q₁⟩ := rnd_low b (add_nonneg u₀ hr.1)
  obtain ⟨p₂, q₂⟩ := rnd_low b (mul_nonneg p₁ m₀)
  obtain ⟨p₃, q₃⟩ := prod_low b 247 p₂ (by linarith [ou.1] : 0 ≤ b.rnd (1 + Machine.uC))
  obtain ⟨p₄, q₄⟩ := rnd_low b (add_nonneg hb p₃)
  obtain ⟨p₅, q₅⟩ := rnd_low b (mul_nonneg ay p₄)
  -- U + r keeps its relative rounding: it is far above the least double
  have q₁' : 0.99999999 * (U + i.r) ≤ b.rnd (Machine.uC + i.r) := by
    have t := η_tri
    have g := U_val
    rw [uU] at q₁ ⊢
    norm_num at t
    linarith [hr.1]
  have m₁ := mul_le_mul_of_nonneg_right q₁' m₀
  have m₂ := mul_le_mul_of_nonneg_left ou.1 p₂
  have m₃ := mul_le_mul_of_nonneg_left q₄ ay
  have rm := mul_nonneg hr.1 m₀
  have um := mul_nonneg U_pos.le m₀
  set V := b.rnd (bp + b.prod 247 (b.rnd (b.rnd (Machine.uC + i.r) * m)) (b.rnd (1 + Machine.uC)))
  have g₁ : 0.9999 * (B + (U + i.r) * m) - 10 * η ≤ V := by linarith
  have g₂ := mul_le_mul_of_nonneg_left g₁ ay
  have g₃ : |i.y| * η ≤ 2 ^ 21 * η := by gcongr
  have yB := mul_nonneg ay B₀
  have yr := mul_nonneg ay rm
  have yu := mul_nonneg ay um
  have g₄ : 0.99989 * (|i.y| * B + |i.y| * (U * m) + |i.y| * (i.r * m)) - 2 ^ 25 * η ≤ b.rnd (|i.y| * V) := by linarith
  have pm : |p| ≤ 1.01 * m + 3.195 * B + 40 * η := by have := abs_left_le p t; linarith
  have z₁ := b.rnd_err (p * i.y)
  rw [abs_mul] at z₁
  have z₂ : U * (|p| * |i.y|) ≤ |i.y| * (0.99995 * B + 20 * η) := by nlinarith
  have z₂' : U * (|p| * |i.y|) ≤ |i.y| * (U * (1.01 * m + 3.195 * B + 40 * η)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pm U_pos.le) ay; linarith
  have z₃ : |(p - t) * i.y| ≤ (1.195 * B + 20 * η) * |i.y| := by rw [abs_mul]; gcongr
  have z₄ : |t * (i.y - y)| ≤ (1.01 * m + 2 * B + 20 * η) * (i.r * |i.y|) := abs_mul_le mo hi
  have z₅ : i.r * (|i.y| * B) ≤ 1 / 2 ^ 50 * (|i.y| * B) := by gcongr; exact hr.2
  have z₆ : i.r * (|i.y| * η) ≤ 1 / 2 ^ 50 * (|i.y| * η) := by gcongr; exact hr.2
  have z₇ : U * (|p| * |i.y|) ≤ |p| * |i.y| := by
    have : 0 ≤ |p| * |i.y| := by positivity
    rw [hU]; linarith
  refine kernel_of_fits b (b.rnd_double _) p₅ ?_ ?_
  · rw [show b.rnd (p * i.y) - t * y = (b.rnd (p * i.y) - p * i.y) + (p - t) * i.y + t * (i.y - y) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [hU] at z₂' g₄ z₁
    linarith
  · have w₁ : |b.rnd (p * i.y)| ≤ |p| * |i.y| + (U * (|p| * |i.y|) + η) := by
      have := abs_left_le (b.rnd (p * i.y)) (p * i.y); rw [abs_mul] at this; linarith
    have w₂ := mul_le_mul_of_nonneg_left w₁ U_pos.le
    have w₃ : U * (U * (|p| * |i.y|)) ≤ 1e-9 * (U * (|p| * |i.y|)) := by
      have : U ≤ 1e-9 := by rw [hU]; norm_num
      have : 0 ≤ U * (|p| * |i.y|) := by have := U_pos; positivity
      gcongr
    have w₄ : U * η ≤ η := by rw [hU]; linarith
    rw [hU] at z₂ z₂' g₄ w₂ w₃ w₄ ⊢
    linarith

/-! ## The closed forms for one part -/

theorem gaCos_neg_sq (y : ℝ) : gaCos (-y ^ 2) = cosh y := by
  unfold gaCos
  split_ifs with h
  · have : y = 0 := by nlinarith [sq_nonneg y]
    simp [this]
  · rw [neg_neg, sqrt_sq_eq_abs, cosh_abs]
theorem gaCos_sq (y : ℝ) : gaCos (y ^ 2) = cos y := by
  unfold gaCos
  rw [ite_eq_left (sq_nonneg y), sqrt_sq_eq_abs, cos_abs]
theorem gaSin_sq (y : ℝ) : gaSin (y ^ 2) * y = sin y := by
  unfold gaSin
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · rw [ite_eq_right (pow_ne_zero 2 h), ite_eq_left (by positivity), sqrt_sq_eq_abs]
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · field_simp
    · rw [sin_neg]; field_simp
theorem gaSin_neg_sq (y : ℝ) : gaSin (-y ^ 2) * y = sinh y := by
  unfold gaSin
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · have p : 0 < y ^ 2 := by positivity
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), neg_neg, sqrt_sq_eq_abs]
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · field_simp
    · rw [sinh_neg]; field_simp
theorem gaCos_zero : gaCos 0 = 1 := by simp [gaCos]
theorem gaSin_zero : gaSin 0 = 1 := by simp [gaSin]

/-! ## Steps that the cases share -/

theorem calc_tiny : Calc 0 500 (Machine.tinyC : ℝ) (2 ^ (-500 : ℤ)) := by
  rw [Machine.tinyC, tiny_eq]; exact .of_ge le_rfl
theorem uC_eq : (Machine.uC : ℝ) = U := by rw [Machine.uC, U_val]; norm_num
theorem calc_u : Calc 0 53 (Machine.uC : ℝ) U := by rw [uC_eq]; exact .of_ge le_rfl
theorem calc_2u : Calc 0 53 (2 * Machine.uC : ℝ) (2 * U) := by
  rw [uC_eq]; exact .of_ge (by have := U_pos; change U ≤ _; linarith)
theorem calc_one_u (b : Build) : Calc 20 1 (b.rnd (1 + Machine.uC)) 1 :=
  ⟨by norm_num, by have := one_u b; rw [abs_le]; constructor <;> linarith [this.1, this.2],
    .inr (by have := one_u b; norm_num; linarith [this.1])⟩
theorem tiny_le : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2 ^ 100 := by
  calc (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ = _ := by norm_num

theorem gaExp_move {a c : ℝ} (h : |a - c| ≤ 0.02) : |exp a - exp c| ≤ 1.02 * |a - c| * exp a := by
  have e : exp a - exp c = -(exp a * (exp (c - a) - 1)) := by rw [mul_sub, ← exp_add]; ring_nf
  have := abs_exp_sub_one_sub_id_le (x := c - a) (by rw [abs_sub_comm]; linarith)
  rw [abs_sub_comm] at h
  have q : (c - a) ^ 2 ≤ 0.02 * |c - a| := by rw [← sq_abs]; nlinarith [abs_nonneg (c - a)]
  have r : |exp (c - a) - 1| ≤ 1.02 * |c - a| := by
    have := abs_add_le (exp (c - a) - 1 - (c - a)) (c - a)
    rw [show exp (c - a) - 1 - (c - a) + (c - a) = exp (c - a) - 1 by ring] at this
    linarith
  rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos _), abs_sub_comm a c]
  have := exp_pos a
  nlinarith

/-- cosh and sinh move by at most cosh per unit, and a little. -/
theorem gaHyp_move {a c : ℝ} (h : |a - c| ≤ 0.02) :
    |cosh a - cosh c| ≤ 1.02 * |a - c| * cosh a ∧ |sinh a - sinh c| ≤ 1.02 * |a - c| * cosh a := by
  have h₁ := gaExp_move h
  have h₂ := gaExp_move (a := -a) (c := -c) (by rwa [show -a - -c = -(a - c) by ring, abs_neg])
  rw [show -a - -c = -(a - c) by ring, abs_neg] at h₂
  rw [cosh_eq, cosh_eq, sinh_eq, sinh_eq]
  constructor
  · rw [show (exp a + exp (-a)) / 2 - (exp c + exp (-c)) / 2 = ((exp a - exp c) + (exp (-a) - exp (-c))) / 2 by ring,
      abs_div, abs_two]
    have := abs_add_le (exp a - exp c) (exp (-a) - exp (-c)); linarith
  · rw [show (exp a - exp (-a)) / 2 - (exp c - exp (-c)) / 2 = ((exp a - exp c) - (exp (-a) - exp (-c))) / 2 by ring,
      abs_div, abs_two]
    have := abs_sub (exp a - exp c) (exp (-a) - exp (-c)); linarith

/-- The computed sinh is at most the computed cosh, and both lie within the kernel's error. -/
theorem hyp_values (b : Build) {k : GaSizes ℝ} (g : k.Good) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 701) :
    let c := b.coshValue k.E x
    let s := b.sinhPlain k.E x
    0.99 ≤ c ∧ |s| ≤ c ∧ cosh x ≤ 1.0015 * c ∧ |c - cosh x| ≤ (1.176 * k.relE + 2.01 * U) * c
      ∧ |s - sinh x| ≤ (1.176 * k.relE + 2.01 * U) * c := by
  intro c s
  obtain ⟨h₁, h₂⟩ := coshValue_err b g.E.1 g.E.2 hx hx'
  change |c - _| ≤ _ at h₁
  change |s - _| ≤ _ at h₂
  obtain ⟨R₁, R₂⟩ := g.relE
  have R₃ := g.lowE
  have u₀ := U_pos
  have t := η_tri
  norm_num at t
  have ηu : η ≤ 0.0001 * U := by rw [U_val]; linarith
  have C₁ := one_le_cosh x
  have S₁ : |sinh x| ≤ cosh x := by rw [abs_sinh]; exact (sinh_lt_cosh _).le.trans_eq (cosh_abs x)
  have U₁ : U ≤ 1e-9 := by rw [U_val]; norm_num
  have u₁ : 0 ≤ U * cosh x := by positivity
  have r₁ : ((expRel k.E : ℚ) : ℝ) * cosh x ≤ 1.001 * (k.relE * cosh x) := by
    calc _ ≤ 1.001 * k.relE * cosh x := by gcongr
      _ = _ := by ring
  have relE₀ : 0 ≤ k.relE := by linarith
  have r₀ : 0 ≤ k.relE * cosh x := by positivity
  have r₂ : k.relE * cosh x ≤ 1 / 1000 * cosh x := by gcongr
  have r₃ : U * cosh x ≤ 1e-9 * cosh x := by gcongr
  have u₂ : U ≤ U * cosh x := by nlinarith
  have s₁ : U * |sinh x| ≤ U * cosh x := by gcongr
  have e₁ : |c - cosh x| ≤ 1.1736 * (k.relE * cosh x) + 2.0045 * (U * cosh x) := by linarith
  have e₂ : |s - sinh x| ≤ 1.1736 * (k.relE * cosh x) + 2.0045 * (U * cosh x) := by linarith
  have ab := abs_le.1 e₁
  have lo : 0.9987 * cosh x ≤ c := by linarith [ab.1]
  have up : cosh x ≤ 1.0015 * c := by linarith
  have m₁ := mul_le_mul_of_nonneg_left up relE₀
  have m₂ := mul_le_mul_of_nonneg_left up u₀.le
  refine ⟨by linarith, ?_, up, by linarith, by linarith⟩
  -- (e − i)/2 against (e + i)/2, rounded alike
  obtain ⟨e₀, i₀⟩ : 0 ≤ b.expValue k.E x ∧ 0 ≤ b.rnd (1 / b.expValue k.E x) := by
    have := (expValue_err b g.E.1 g.E.2 hx (hx'.trans (by norm_num))).2.1
    exact ⟨this, b.rnd_nonneg (by positivity)⟩
  change |b.rnd (b.rnd (b.expValue k.E x - b.rnd (1 / b.expValue k.E x)) * (1 / 2))|
    ≤ b.rnd (b.rnd (b.expValue k.E x + b.rnd (1 / b.expValue k.E x)) * (1 / 2))
  generalize b.expValue k.E x = e at *
  generalize b.rnd (1 / e) = i at *
  have w₁ : b.rnd (e - i) ≤ b.rnd (e + i) := b.rnd_mono (by linarith)
  have w₂ : -b.rnd (e + i) ≤ b.rnd (e - i) := by rw [← b.rnd_neg]; exact b.rnd_mono (by linarith)
  refine abs_le.2 ⟨?_, b.rnd_mono (by linarith)⟩
  rw [← b.rnd_neg]; exact b.rnd_mono (by linarith)

/-! ## C and S by their series -/

/-- What the series give at a double `z'` for `z`, `t` apart. -/
theorem gaSeries_fits (b : Build) {k : GaSizes ℝ} (g : k.Good) {z z' bz T : ℝ} (hz : |z'| ≤ 1 / 4) (hT : 0 ≤ T)
    (ht : |z' - z| ≤ 1.01 * T) (hT' : T ≤ 1 / 60) (hb : Calc 200 500 bz T) :
    let v := b.gaSmallD k z' bz
    IsDouble v.1.1 ∧ Fits v.1.1 v.1.2 (b.rnd (113 / 100)) (gaCos z)
      ∧ IsDouble v.2.1 ∧ Calc 300 60 v.2.2 (k.errS + 0.17 * T) ∧ |v.2.1 - gaSin z| ≤ 1.06 * (k.errS + 0.17 * T)
      ∧ |gaSin z| ≤ 1.0458 ∧ |v.2.1| ≤ 1.0434 := by
  intro v
  have hU := U_val
  have ct := η_tri
  norm_num at ct
  obtain ⟨c, s⟩ := gaSmall_err b g.Cs.1 g.Cs.2 g.Ss.1 g.Ss.2 (z := z') (z' := z') (bz := 0) hz (by simp) (by norm_num)
  simp only [mul_zero, add_zero] at c s
  change |v.1.1 - _| ≤ _ at c
  change |v.2.1 - _| ≤ _ at s
  obtain ⟨C₁, C₂⟩ := g.errC; obtain ⟨S₁, S₂⟩ := g.errS
  have C₃ := g.lowC; have S₃ := g.lowS
  have z₁ : |z| ≤ 0.28 := by have := abs_right_le z' z; linarith
  have lc := gaCos_lip (z := z') (w := z) (by linarith) z₁
  have ls := gaSin_lip (z := z') (w := z) (by linarith) z₁
  have sq : z' ^ 2 ≤ 1 / 16 := by have := abs_le.1 hz; nlinarith
  have sq₀ := sq_nonneg z'
  have tc := gaCos_tail (z := z') (by linarith) (n := 2) (by norm_num)
  have ts := gaSin_tail (z := z') (by linarith) (n := 2) (by norm_num)
  have cc : |gaCos z'| ≤ 1.1279 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, sq_abs] at tc ⊢
    have := abs_le.1 tc; have := abs_le.1 hz
    rw [abs_le]; constructor <;> linarith
  have ss : |gaSin z'| ≤ 1.0423 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, sq_abs] at ts ⊢
    have := abs_le.1 ts; have := abs_le.1 hz
    rw [abs_le]; constructor <;> linarith
  have u₀ := U_pos
  have cC : Calc 0 53 k.errC k.errC := .of_mul C₃
  have cS : Calc 0 53 k.errS k.errS := .of_mul S₃
  have c₅₃ : Calc 1 1 (b.rnd (53 / 100)) (53 / 100) := by
    simpa using (Calc.of_ge (m := 1) (x := (53 / 100 : ℝ)) (by norm_num)).rnd b
  have c₁₇ : Calc 1 3 (b.rnd (17 / 100)) (17 / 100) := by
    simpa using (Calc.of_ge (m := 3) (x := (17 / 100 : ℝ)) (by norm_num)).rnd b
  have m₁ : Calc 1 0 (b.rnd (113 / 100)) (113 / 100) := by
    simpa using (Calc.of_ge (m := 0) (x := (113 / 100 : ℝ)) (by norm_num)).rnd b
  have bC : Calc 207 501 v.1.2 (k.errC + 53 / 100 * T) :=
    ((((cC.add (c₅₃.prod b 204 hb).1).rnd b (by norm_num) (by norm_num)).up b 203 (by norm_num) (by norm_num)).rnd b
      (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)
  have bS : Calc 207 503 v.2.2 (k.errS + 17 / 100 * T) :=
    ((((cS.add (c₁₇.prod b 206 hb).1).rnd b (by norm_num) (by norm_num)).up b 205 (by norm_num) (by norm_num)).rnd b
      (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)
  have g₁ := bC.ge; have g₂ := bC.le; have m₂ := m₁.ge; have m₃ := m₁.le; have g₃ := bS.ge
  have dc : ∀ N, IsDouble (b.horner b.cosCoef z' (N + 1) 0) := fun N => by cases N <;> exact b.rnd_double _
  have ds : ∀ N, IsDouble (b.horner b.sinCoef z' (N + 1) 0) := fun N => by cases N <;> exact b.rnd_double _
  have c' : |v.1.1 - gaCos z| ≤ |v.1.1 - gaCos z'| + |gaCos z' - gaCos z| := abs_sub_le _ _ _
  have s' : |v.2.1 - gaSin z| ≤ |v.2.1 - gaSin z'| + |gaSin z' - gaSin z| := abs_sub_le _ _ _
  refine ⟨?_, ⟨bC.pos, m₁.pos, by linarith, by linarith, ?_, ?_⟩, ?_, ⟨?_, ?_, .inr ?_⟩, by linarith, ?_, ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, k.Cs = n + 1 := ⟨k.Cs - 1, by have := g.Cs.1; omega⟩
    change IsDouble (b.horner b.cosCoef z' k.Cs 0); rw [hn]; exact dc n
  · have := abs_right_le (gaCos z') (gaCos z); linarith
  · have : |v.1.1| ≤ 1.1279 + 1.05 * (1.001 * k.errC) := by have := abs_left_le v.1.1 (gaCos z'); linarith
    rw [hU] at *; linarith
  · obtain ⟨n, hn⟩ : ∃ n, k.Ss = n + 1 := ⟨k.Ss - 1, by have := g.Ss.1; omega⟩
    change IsDouble (b.horner b.sinCoef z' k.Ss 0); rw [hn]; exact ds n
  · linarith
  · have := bS.near; have := bS.nonneg; norm_num at *; linarith
  · have : (2 : ℝ) ^ (-60 : ℤ) = 2 ^ (-53 : ℤ) * 2 ^ (-7 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    have w : (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 := by norm_num
    rw [this, w]
    unfold U at S₃
    linarith
  · have := abs_right_le (gaSin z') (gaSin z); linarith
  · have := abs_left_le v.2.1 (gaSin z'); linarith

/-- An input: a double, 0 or far above the subnormal range, within `r·|y'|` of `y`. -/
structure GaInput.Reads (i : GaInput ℝ) (y : ℝ) : Prop where
  double : IsDouble i.y
  far : i.y = 0 ∨ 2 ^ (-200 : ℤ) ≤ |i.y|
  rel : i.r = 0 ∨ i.r = 1 / 2 ^ 50
  close : |i.y - y| ≤ i.r * |i.y|

namespace GaInput.Reads
variable {i : GaInput ℝ} {y : ℝ}
theorem r_nonneg (h : i.Reads y) : 0 ≤ i.r := by rcases h.rel with e | e <;> rw [e]; norm_num
theorem r_le (h : i.Reads y) : i.r ≤ 1 / 2 ^ 50 := by rcases h.rel with e | e <;> rw [e]; norm_num
theorem calc_r (h : i.Reads y) : Calc 0 50 i.r i.r := by
  rcases h.rel with e | e <;> rw [e]
  · exact .zero _
  · exact .of_ge (by norm_num)
theorem calc_y (h : i.Reads y) : Calc 0 200 |i.y| |i.y| := by
  rcases h.far with e | e
  · rw [e, abs_zero]; exact .zero _
  · exact .of_ge e
end GaInput.Reads

end Libq

end
