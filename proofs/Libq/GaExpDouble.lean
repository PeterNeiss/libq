module

public import Libq.GaExpCore
public import Libq.Trig
public import Libq.Hyperbolic

/-!
# exp of a multivector in double

The double tier of exp (`shared_values`, `series_values` and `fp_pass` in include/q/units/detail/geoalg_exp.hpp), in
every build: `C` and `S` of `e^x = e^a (C + S y)`, and each part. The values are rounded as the code rounds them. The
bounds are the code's formulas in exact arithmetic: what its `double`s make of them is within a hundredth, and each
error here is at most 1.1 times the formula, where the decision allows 1.2.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The code -/

/-- What the bits of the output choose: the terms of e^x, sin, cos and the two series, and the errors stated for them
(`exp_k::Rel`, `trig_k::Rel` and `AbsX`, `c_small_err`, `s_small_err`). -/
structure GaSizes (α : Type) where
  E : ℕ
  S : ℕ
  C : ℕ
  Ss : ℕ
  Cs : ℕ
  relE : α
  relT : α
  absX : α
  errC : α
  errS : α

/-- `shared_fp`: e^a, `C`, `S` and, for one part, `S·y`, with their bounds; the last two
are known before `C` and `S`. -/
structure GaShared (α : Type) where
  E : α
  bE : α
  C : α
  bC : α
  S : α
  bS : α
  SY : α
  bSY : α
  Cmax : α
  Smax : α

/-- A part of `y`: its square, its double, and how far that may be from the input, relatively. -/
structure GaInput (α : Type) where
  sq : ℤ
  y : α
  r : α

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `U` and `tiny`; `up`, with the place of its product. -/
def uC : α := 1 / 2 ^ 53
def tinyC : α := 1 / 2 ^ 500
def up (n : ℕ) (x : α) : α := b.prod n x (1 + 1 / 2 ^ 30)

/-- e^a and its bound; 1 and 0 without a scalar part. -/
def gaScaleD (k : GaSizes α) : Option (α × α) → α × α
  | none => (1, 0)
  | some (a, r) =>
    let e := b.expValue k.E a
    (e, b.rnd (b.up 200 (b.rnd (b.rnd (b.prod 201 k.relE e + tinyC) + b.prod 202 (b.rnd (e * |a|)) r))))

/-- `series_values`. -/
def gaSmallD (k : GaSizes α) (z bz : α) : (α × α) × (α × α) :=
  ((b.horner b.cosCoef z k.Cs 0, b.rnd (b.up 203 (b.rnd (k.errC + b.prod 204 (b.rnd (53 / 100)) bz)))),
   (b.horner b.sinCoef z k.Ss 0, b.rnd (b.up 205 (b.rnd (k.errS + b.prod 206 (b.rnd (17 / 100)) bz)))))

/-- `shared_values` for one part of `y`. -/
def gaSharedOne (k : GaSizes α) (e : α × α) (i : GaInput α) : GaShared α :=
  let ay := |i.y|
  let br := b.rnd (ay * i.r)
  if i.sq = 0 ∨ ay ≤ 1 / 2 then
    let bz := b.rnd (b.up 207 (b.rnd (b.prod 208 (b.rnd (uC * ay)) ay + b.prod 209 (b.rnd (2 * br)) ay)) + tinyC)
    let v := b.gaSmallD k (b.rnd (b.rnd ((-i.sq : ℤ) * i.y) * i.y)) bz
    let m := b.rnd (b.rnd (113 / 100) * ay)
    ⟨e.1, e.2, v.1.1, v.1.2, v.2.1, v.2.2, b.rnd (v.2.1 * i.y),
      b.rnd (b.up 210 (b.rnd (b.rnd (b.prod 211 v.2.2 ay + b.prod 212 (b.rnd (105 / 100)) br) + b.prod 213 uC m))),
      b.rnd (113 / 100), m⟩
  else if i.sq < 0 then
    let x := b.rnd (b.rnd (b.prod 214 k.absX (max 1 ay) + tinyC) + b.prod 215 ay i.r)
    let c := b.rnd (b.up 216 (b.rnd (k.relT + x)))
    ⟨e.1, e.2, b.trig k.S k.C 1 i.y, c, 1, 0, b.trig k.S k.C 0 i.y, c, 1, 1⟩
  else
    let rel := b.rnd (k.relE + uC)
    let c := b.coshValue k.E ay
    let s := b.sinhPlain k.E ay
    let m := b.rnd (c * (1 + 4 * uC))
    ⟨e.1, e.2, c, b.rnd (b.up 217 (b.rnd (c * b.rnd (b.rnd (rel + 2 * uC) + b.prod 218 ay i.r)))), 1, 0,
      if i.y < 0 then -s else s,
      b.rnd (b.up 219 (b.rnd (c * b.rnd (b.rnd (rel + b.prod 220 ay i.r) + uC)))), m, m⟩

/-- `Σ yⱼ²`, `z = Σ -sqⱼ yⱼ²` and `Σ rⱼ yⱼ²`, over the parts whose square is not 0. -/
def gaSquares (ys : List (GaInput α)) : α × α × α :=
  ys.foldl (fun t i => if i.sq = 0 then t else
    (b.rnd (i.y * i.y + t.1), b.rnd (-(i.sq : α) * (i.y * i.y) + t.2.1), b.rnd (b.rnd (i.r * i.y) * i.y + t.2.2)))
    (0, 0, 0)

/-- `z` and its bound: from the value indices, where the code takes it from them, else from the squares. -/
def gaZ (ys : List (GaInput α)) : Option α → α × α
  | some z => (z, tinyC)
  | none =>
    let t := b.gaSquares ys
    (t.2.1, b.rnd (b.up 221 (b.rnd (b.prod 222 (b.rnd ((ys.length + 2 : ℕ) * uC)) t.1 + b.prod 223 2 t.2.2)) + tinyC))

/-- `shared_values` for two parts or more, from `z` and its bound. -/
def gaSharedMany (k : GaSizes α) (e : α × α) (z bz : α) : GaShared α :=
  if |z| ≤ 1 / 4 then
    let v := b.gaSmallD k z bz
    ⟨e.1, e.2, v.1.1, v.1.2, v.2.1, v.2.2, 0, 0, b.rnd (113 / 100), b.rnd (113 / 100)⟩
  else
    let l := b.root |z|
    let i := b.rnd (1 / l)
    let bl := b.rnd (b.prod 224 (b.rnd (b.rnd (1 / 2 * bz) * i)) (1 + 1 / 2 ^ 50) + b.prod 225 uC l)
    if 0 < z then
      let x := b.rnd (b.rnd (b.prod 226 k.absX (max 1 l) + tinyC) + bl)
      let m := b.rnd (i * (1 + 2 * uC))
      ⟨e.1, e.2, b.trig k.S k.C 1 l, b.rnd (b.up 227 (b.rnd (k.relT + x))), b.rnd (b.trig k.S k.C 0 l * i),
        b.rnd (b.up 228 (b.rnd (b.prod 229 (b.rnd (b.rnd (b.rnd (k.relT + x) + b.prod 230 bl i) * i)) (b.rnd (1 + uC))
          + b.prod 231 (2 * uC) m))), 0, 0, 1, m⟩
    else
      let rel := b.rnd (b.rnd (k.relE + bl) + uC)
      let c := b.coshValue k.E l
      let m := b.rnd (c * (1 + 4 * uC))
      let m' := b.rnd (b.rnd (m * i) * (1 + 2 * uC))
      ⟨e.1, e.2, c, b.rnd (b.up 232 (b.rnd (c * b.rnd (rel + 2 * uC)))), b.rnd (b.sinhPlain k.E l * i),
        b.rnd (b.up 233 (b.rnd (b.prod 234 (b.rnd (b.rnd (b.prod 235 m (b.rnd (rel + uC))
          + b.prod 236 (b.rnd (m * bl)) i) * i)) (b.rnd (1 + uC)) + b.prod 237 (2 * uC) m'))), 0, 0, m, m'⟩

/-- `times_e`: e^a times `w`, `w` within `bw` and at most `m`. -/
def gaTimesE (scaled : Bool) (v : GaShared α) (w bw m : α) : α × α :=
  if scaled then
    (b.rnd (v.E * w), b.rnd (b.rnd (b.rnd (b.prod 238 |v.E| bw + b.prod 239 m v.bE) + b.prod 240 v.bE bw)
      + b.prod 241 (b.rnd (b.rnd (uC * |v.E|) * m)) (b.rnd (1 + uC))))
  else (w, bw)

/-- The blade part of `y`, for two parts or more: `p = e^a S`, its bound and its size, times `y`. -/
def gaBladeD (scaled : Bool) (v : GaShared α) (i : GaInput α) : α × α :=
  let m := b.rnd (b.rnd (|v.E| * v.Smax) * (b.rnd (1 + uC)))
  let t : α × α × α := if scaled then
    (b.rnd (v.E * v.S), b.up 242 (b.rnd (b.rnd (b.rnd (b.prod 243 |v.E| v.bS + b.prod 244 v.Smax v.bE)
      + b.prod 245 v.bE v.bS) + b.prod 246 uC m)), m) else (v.S, v.bS, v.Smax)
  (b.rnd (t.1 * i.y),
    b.rnd (|i.y| * b.rnd (t.2.1 + b.prod 247 (b.rnd (b.rnd (uC + i.r) * t.2.2)) (b.rnd (1 + uC)))))

/-- The bound that a part is decided with. -/
def gaFinal (B : α) : α := b.rnd (b.up 248 B + tinyC)

/-- `fp_pass`: a part's value and bound, the scalar part's (`none`) or a blade's. -/
def gaPartD (k : GaSizes α) (a : Option (α × α)) (ys : List (GaInput α)) (zExact : Option α)
    (part : Option (GaInput α)) :
    α × α :=
  let e := b.gaScaleD k a
  match ys, part with
  | [i], none => let v := b.gaSharedOne k e i; b.gaTimesE a.isSome v v.C v.bC v.Cmax
  | [i], some _ => let v := b.gaSharedOne k e i; b.gaTimesE a.isSome v v.SY v.bSY v.Smax
  | _, none => let z := b.gaZ ys zExact; let v := b.gaSharedMany k e z.1 z.2; b.gaTimesE a.isSome v v.C v.bC v.Cmax
  | _, some i => let z := b.gaZ ys zExact; b.gaBladeD a.isSome (b.gaSharedMany k e z.1 z.2) i

end Machine

/-! ## C and S move little with z -/

theorem pow_sub_pow_le {r x y : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (k : ℕ) :
    |x ^ (k + 1) - y ^ (k + 1)| ≤ (k + 1) * r ^ k * |x - y| := by
  have r₀ : 0 ≤ r := (abs_nonneg _).trans hx
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1 + 1) - y ^ (k + 1 + 1) = x * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * y ^ (k + 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    calc _ ≤ r * ((k + 1) * r ^ k * |x - y|) + |x - y| * r ^ (k + 1) := by gcongr
      _ = _ := by push_cast; ring

/-- A series `Σ (-z)^k / d k` whose coefficients fall by 1/12 at least, at two places up to 0.28. -/
theorem series_lip {f : ℝ → ℝ} {d : ℕ → ℕ} (hf : ∀ z : ℝ, HasSum (fun k : ℕ => (-z) ^ k / (d k : ℝ)) (f z))
    (d₀ : ∀ k, 0 < d k)
    (step : ∀ k, 12 * d (k + 1) ≤ d (k + 2)) {z w : ℝ} (hz : |z| ≤ 0.28) (hw : |w| ≤ 0.28) :
    |f z - f w| ≤ 1.05 / d 1 * |z - w| := by
  have h := (hf z).sub (hf w)
  have t : ∀ k : ℕ, |(-z) ^ (k + 1) / d (k + 1) - (-w) ^ (k + 1) / d (k + 1)| ≤ |z - w| / d 1 * (1 / 21) ^ k := by
    intro k
    have p : (0 : ℝ) < d (k + 1) := by exact_mod_cast d₀ _
    have p₁ : (0 : ℝ) < d 1 := by exact_mod_cast d₀ _
    have m := pow_sub_pow_le (x := -z) (y := -w) (r := 0.28) (by rwa [abs_neg]) (by rwa [abs_neg]) k
    rw [show -z - -w = -(z - w) by ring, abs_neg] at m
    have g : (k + 1 : ℝ) * 0.28 ^ k * d 1 ≤ d (k + 1) * (1 / 21) ^ k := by
      clear m p
      induction k with
      | zero => simp
      | succ k ih =>
        have s : (12 : ℝ) * d (k + 1) ≤ d (k + 1 + 1) := by exact_mod_cast step k
        have q : (0 : ℝ) < d (k + 1) := by exact_mod_cast d₀ _
        have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have a : ((k + 1 : ℕ) + 1 : ℝ) * 0.28 ^ (k + 1) * d 1 ≤ 0.56 * ((k + 1 : ℝ) * 0.28 ^ k * d 1) := by
          push_cast; rw [pow_succ]
          have : (0 : ℝ) ≤ 0.28 ^ k * d 1 := by positivity
          nlinarith
        calc _ ≤ 0.56 * ((d (k + 1) : ℝ) * (1 / 21) ^ k) := a.trans (by gcongr)
          _ ≤ 12 * d (k + 1) * ((1 / 21) ^ k * (1 / 21)) := by
            have : (0 : ℝ) ≤ d (k + 1) * (1 / 21) ^ k := by positivity
            nlinarith
          _ ≤ _ := by rw [pow_succ]; gcongr
    rw [← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p]
    calc _ ≤ (k + 1 : ℝ) * 0.28 ^ k * |z - w| := m
      _ = (k + 1 : ℝ) * 0.28 ^ k * d 1 * (|z - w| / d 1) := by field_simp
      _ ≤ d (k + 1) * (1 / 21) ^ k * (|z - w| / d 1) := by gcongr
      _ = _ := by ring
  have s := hasSum_tail_le h 1 (by norm_num : (0 : ℝ) ≤ 1 / 21) (by norm_num) (A := |z - w| / d 1) t
  simp only [sum_range_one, pow_zero, sub_self, sub_zero] at s
  refine s.trans ?_
  rw [show 1.05 / (d 1 : ℝ) * |z - w| = |z - w| / d 1 * 1.05 by ring]
  gcongr
  norm_num

theorem gaCos_lip {z w : ℝ} (hz : |z| ≤ 0.28) (hw : |w| ≤ 0.28) : |gaCos z - gaCos w| ≤ 0.525 * |z - w| := by
  have h := series_lip (d := fun k => (2 * k).factorial) gaCos_hasSum (fun k => Nat.factorial_pos _) (fun k => ?_) hz hw
  · norm_num [Nat.factorial] at h ⊢; linarith
  · rw [show 2 * (k + 2) = 2 * (k + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos (2 * (k + 1)), Nat.zero_le k, Nat.mul_le_mul (by omega : 4 ≤ 2 * (k + 1) + 1 + 1)
      (by omega : 3 ≤ 2 * (k + 1) + 1)]
theorem gaSin_lip {z w : ℝ} (hz : |z| ≤ 0.28) (hw : |w| ≤ 0.28) : |gaSin z - gaSin w| ≤ 0.176 * |z - w| := by
  have h := series_lip (d := fun k => (2 * k + 1).factorial) gaSin_hasSum
    (fun k => Nat.factorial_pos _) (fun k => ?_) hz hw
  · norm_num [Nat.factorial] at h ⊢; linarith [abs_nonneg (z - w)]
  · rw [show 2 * (k + 2) + 1 = 2 * (k + 1) + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * (k + 1) + 1 + 1),
      Nat.factorial_succ (2 * (k + 1) + 1), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le k])

/-! ## The series in double, |z| ≤ ¼ -/

/-- `c_small_err` and `s_small_err`, before `up`: Horner's error for `|z| ≤ 0.26` and the first term left out. -/
def cSmall (N : ℕ) : ℚ := (hornerBound cosA (fun k => coefErr (2 * k).factorial) (26 / 100) 0 N 0).2
  + (26 / 100) ^ N / (2 * N).factorial * (101 / 100)
def sSmall (N : ℕ) : ℚ := (hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) (26 / 100) 0 N 0).2
  + (26 / 100) ^ N / (2 * N + 1).factorial * (101 / 100)

/-- The sizes that the theorems cover, and that the stated errors are at least what is proved.
`Check.lean` finds this for every size the code has. -/
def GaSizes.Ok (k : GaSizes ℚ) : Bool :=
  4 ≤ k.E ∧ k.E ≤ 13 ∧ 3 ≤ k.S ∧ k.S ≤ 9 ∧ 3 ≤ k.C ∧ k.C ≤ 10 ∧ 2 ≤ k.Ss ∧ k.Ss ≤ 10 ∧ 2 ≤ k.Cs ∧ k.Cs ≤ 10
    ∧ expRel k.E ≤ 1.001 * k.relE ∧ trigRel k.S k.C ≤ 1.001 * k.relT ∧ 1.2 / 2 ^ 109 ≤ k.absX
    ∧ cSmall k.Cs ≤ 1.001 * k.errC ∧ sSmall k.Ss ≤ 1.001 * k.errS ∧ u ≤ k.relE ∧ u ≤ k.relT ∧ u ≤ k.errC
    ∧ u / 8 ≤ k.errS ∧ k.relE ≤ 1 / 1000 ∧ k.relT ≤ 1 / 1000 ∧ k.errC ≤ 1 / 1000
    ∧ k.errS ≤ 1 / 1000 ∧ k.absX ≤ 1 / 2 ^ 100

/-- One of the two: a polynomial's rounding, its rest, and the move of the argument. -/
theorem small_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) {f : ℝ → ℝ} {c : ℕ → ℝ} {a e : ℕ → ℚ} {d : ℕ → ℕ}
    (ha : ∀ k, a k = (-1) ^ k / d k) (he : ∀ k, 0 ≤ e k) (hc : ∀ i < N, |c i - a i| ≤ e i * |(a i : ℝ)|) {z z' L : ℝ}
    (hz : |z'| ≤ 1 / 4) (tail : |f z' - ∑ i ∈ range N, (-z') ^ i / d i| ≤ 1.06 * (|z'| ^ N / d N))
    (lip : |f z' - f z| ≤ L) :
    |b.horner c z' N 0 - f z|
      ≤ (((hornerBound a e (26 / 100) 0 N 0).2 + (26 / 100) ^ N / d N * (101 / 100) : ℚ) : ℝ) + L := by
  have h := (horner_err b (Z := 26 / 100) (Dz := 0) (z := z') (z' := z') (c := c) (a := a) (e := e)
    (by norm_num) le_rfl he
    (by push_cast; linarith) (by simp) N 0 fun i hi => by rw [zero_add]; exact hc i hi).2
  have p : polyFrom (fun k => ((a k : ℚ) : ℝ)) z' N 0 = ∑ i ∈ range N, (-z') ^ i / d i := by
    rw [polyFrom_eq]
    refine sum_congr rfl fun k _ => ?_
    rw [zero_add, ha]; push_cast
    rw [neg_pow z' k]; ring
  rw [p] at h
  have t : 1.06 * (|z'| ^ N / d N) ≤ (0.26 : ℝ) ^ N / d N * 1.01 := by
    have q : 1.06 * |z'| ^ N ≤ (0.26 : ℝ) ^ N * 1.01 := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      have i₁ : |z'| ^ n ≤ (0.26 : ℝ) ^ n := pow_le_pow_left₀ (abs_nonneg _) (by linarith) n
      have i₂ : |z'| ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg z']
      have i₃ : (0 : ℝ) ≤ 0.26 ^ n := by positivity
      calc _ = 1.06 * (|z'| ^ n * |z'| ^ 2) := by rw [pow_add]
        _ ≤ 1.06 * (0.26 ^ n * (1 / 16)) := by gcongr
        _ ≤ _ := by rw [pow_add]; nlinarith
    calc _ = 1.06 * |z'| ^ N / d N := by ring
      _ ≤ (0.26 : ℝ) ^ N * 1.01 / d N := by gcongr
      _ = _ := by ring
  push_cast
  norm_num at t tail h ⊢
  tri

/-- **`series_values`**: `C` and `S` at a double `z'` within `bz` of `z`. -/
theorem gaSmall_err (b : Build) {NC NS : ℕ} (h₁ : 2 ≤ NC) (h₂ : NC ≤ 10) (h₃ : 2 ≤ NS) (h₄ : NS ≤ 10) {z z' bz : ℝ}
    (hz : |z'| ≤ 1 / 4) (hb : |z' - z| ≤ bz) (hb' : bz ≤ 1 / 100) :
    |b.horner b.cosCoef z' NC 0 - gaCos z| ≤ 1.05 * ((cSmall NC : ℚ) + 0.53 * bz)
      ∧ |b.horner b.sinCoef z' NS 0 - gaSin z| ≤ 1.05 * ((sSmall NS : ℚ) + 0.17 * bz) := by
  have nn : ∀ n : ℕ, (0 : ℚ) ≤ coefErr n := coefErr_nonneg
  have hz₁ : |z'| ≤ 0.26 := by linarith
  have hz₂ : |z| ≤ 0.26 := by have := abs_right_le z' z; linarith
  have b₀ : 0 ≤ bz := (abs_nonneg _).trans hb
  have hc := small_err b h₁ (f := gaCos) (c := b.cosCoef) (a := cosA) (d := fun k => (2 * k).factorial) (fun k => rfl)
    (fun k => nn _) (fun i hi => cosCoef_err b (by omega)) hz (gaCos_tail (by linarith) (by omega))
    (gaCos_lip (hz₁.trans (by norm_num)) (hz₂.trans (by norm_num)))
  have hs := small_err b h₃ (f := gaSin) (c := b.sinCoef) (a := sinA) (d := fun k => (2 * k + 1).factorial)
    (fun k => rfl)
    (fun k => nn _) (fun i hi => sinCoef_err b (by omega)) hz (gaSin_tail (by linarith) (by omega))
    (gaSin_lip (hz₁.trans (by norm_num)) (hz₂.trans (by norm_num)))
  have c₀ : (0 : ℝ) ≤ (cSmall NC : ℚ) := by
    have := (hornerBound_nonneg cosA (fun k => coefErr (2 * k).factorial) (Z := 26 / 100) (Dz := 0) (by norm_num) le_rfl
      (fun k => nn _) NC 0).2
    have : 0 ≤ cSmall NC := by unfold cSmall; positivity
    exact_mod_cast this
  have s₀ : (0 : ℝ) ≤ (sSmall NS : ℚ) := by
    have := (hornerBound_nonneg sinA (fun k => coefErr (2 * k + 1).factorial) (Z := 26 / 100) (Dz := 0)
      (by norm_num) le_rfl
      (fun k => nn _) NS 0).2
    have : 0 ≤ sSmall NS := by unfold sSmall; positivity
    exact_mod_cast this
  change _ ≤ ((cSmall NC : ℚ) : ℝ) + _ at hc
  change _ ≤ ((sSmall NS : ℚ) : ℝ) + _ at hs
  constructor <;> linarith

end Libq

end
