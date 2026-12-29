module

public import Libq.GaExpDoubleKernel
public import Libq.GaExpQuick
public import Libq.DDTrigFull
public import Libq.DDHyp
public import Libq.HypCall
public import Libq.SinCos

/-!
# exp of a multivector in double-double

The pair tier of exp (`shared_dd_values` and `dd_pass` in include/q/units/detail/geoalg_exp.hpp), in every build and for
both sets of its kernels: `e^a`, `C`, `W = sin λ` or `sinh λ` and `1/λ` as pairs, and each part. Values and bounds are
rounded as the code rounds them. The code doubles its bound before the decision, which leaves the proof more room than
the double tier has.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The code -/

/-- A set of kernels: e^x, sin and cos (`true`), and the constants of their bounds. -/
structure GaSet (α : Type) where
  exp : DD α → DD α
  trig : Bool → DD α → DD α
  Rel : α
  RelX : α
  Abs : α
  Red : α

/-- A part of `y`: its square, its pair, and how far that may be from the input, relatively. -/
structure GaPair (α : Type) where
  sq : ℤ
  y : DD α
  r : α

/-- `shared_dd`, where the code keeps it. -/
structure GaSharedDD (α : Type) where
  E : DD α
  C : DD α
  W : DD α
  I : DD α
  bE : α
  bC : α
  bW : α
  rL : α
  Cmax : α
  Wmax : α

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `1 + 2^-40` and `1 + 2^-50`. -/
def k40 : α := 1 + 1 / 2 ^ 40
def k50 : α := 1 + 1 / 2 ^ 50
/-- `U²`. -/
def uu : α := 1 / 2 ^ 106

/-- e^a and its bound; 1 and 0 without a scalar part. -/
def gaScaleP (k : GaSet α) : Option (DD α × α) → DD α × α
  | none => (⟨1, 0⟩, 0)
  | some (a, r) =>
    let e := k.exp a
    (e, b.rnd (b.ddExpBound k.Rel k.RelX a.hi e.hi + b.prod 250 (b.rnd (e.hi * |a.hi|)) r))

/-- cosh and sinh of a pair `x` from 0 up, with the bound for `x` within `d`. -/
def gaHypP (k : GaSet α) (x : DD α) (d : α) : DD α × DD α × α :=
  let c := b.ddHyp k.exp true x
  (c, b.ddHyp k.exp false x, b.rnd (b.rnd (b.prod 251 (b.rnd (b.rnd (b.ddExpRel k.Rel k.RelX x.hi + 20 * uu) * c.hi))
    k40
    + b.prod 252 c.hi d) + 1 / 2 ^ 500))

/-- `shared_dd_values` for one part of `y`. -/
def gaPairOne (k : GaSet α) (e : DD α × α) (i : GaPair α) : GaSharedDD α :=
  let ay := |i.y.hi|
  if i.sq < 0 then
    let t := b.rnd (b.ddTrigBound k.Abs k.Red i.y.hi + b.prod 253 ay i.r)
    ⟨e.1, k.trig true i.y, k.trig false i.y, ⟨1, 0⟩, e.2, t, t, 0, 1, 1⟩
  else if 0 < i.sq then
    let v := b.gaHypP k ⟨ay, if i.y.hi < 0 then -i.y.lo else i.y.lo⟩ (b.rnd (ay * i.r))
    let m := b.rnd (v.1.hi * k50)
    ⟨e.1, v.1, if i.y.hi < 0 then ddNeg v.2.1 else v.2.1, ⟨1, 0⟩, e.2, v.2.2, v.2.2, 0, m, m⟩
  else ⟨e.1, ⟨1, 0⟩, i.y, ⟨1, 0⟩, e.2, 0, b.rnd (ay * i.r), 0, 1, b.rnd (ay * k50)⟩

/-- A step of the sum of squares: the first square is taken as it is, the next ones' high parts are added exactly. The
state: the sum `hi`, `lo` (none before the first), the squares' sizes and their input errors. -/
def gaSquareStep (exact : Bool) (s : Option (DD α) × α × α) (i : GaPair α) : Option (DD α) × α × α :=
  if i.sq = 0 then s else
    let q := if exact then b.twoProd i.y.hi i.y.hi else b.ddSqr i.y
    let p := if 0 < i.sq then ddNeg q else q
    (some (match s.1 with
      | none => p
      | some z => let t := b.twoSum z.hi p.hi; ⟨t.hi, b.rnd (z.lo + b.rnd (t.lo + p.lo))⟩),
      b.rnd (s.2.1 + |p.hi|), if exact then s.2.2 else b.rnd (i.r * q.hi + s.2.2))

/-- `z = Σ -sqⱼ yⱼ²` and its bound: from the value indices, or summed. -/
def gaPairZ (exact : Bool) (ys : List (GaPair α)) : Option α → DD α × α
  | some z => (⟨z, 0⟩, 1 / 2 ^ 500)
  | none =>
    let s := ys.foldl (b.gaSquareStep exact) (none, 0, 0)
    let z := s.1.getD ⟨0, 0⟩
    (b.twoSum z.hi z.lo, b.rnd (b.up 254 (b.rnd (b.prod 255 ((ys.length * (ys.length + 3) / 2 + 8 : ℕ) * uu)
      s.2.1 + b.prod 256 2 s.2.2))
      + 1 / 2 ^ 500))

/-- `shared_dd_values` for two parts or more; none where the code leaves the call to the integer path. -/
def gaPairMany (k : GaSet α) (e : DD α × α) (z : DD α) (bz : α) : Option (GaSharedDD α) :=
  let az := |z.hi|
  if az ≤ 2 * bz then none else
    let s := b.sqrtInv (if 0 < z.hi then z else ddNeg z)
    let rl := b.rnd (7 * uu + b.rnd (b.rnd (1 / 2 * bz) / b.rnd (az - bz)))
    let dl := b.rnd (b.rnd (s.1.hi * rl) * k40)
    let r := b.rnd (b.prod 257 rl k40 + 32 * uu)
    if 0 < z.hi then
      let t := b.rnd (b.ddTrigBound k.Abs k.Red s.1.hi + dl)
      some ⟨e.1, k.trig true s.1, k.trig false s.1, s.2, e.2, t, t, r, 1, 1⟩
    else
      let v := b.gaHypP k s.1 dl
      let m := b.rnd (v.1.hi * k50)
      some ⟨e.1, v.1, v.2.1, s.2, e.2, v.2.2, v.2.2, r, m, m⟩

/-- `aE`, at least |e^a|, and `times_e`: e^a times `w`, `w` within `bw` and at most `m`. -/
def gaPairE (v : GaSharedDD α) : α := b.rnd (|v.E.hi| * k50)
def gaPairTimes (scaled : Bool) (v : GaSharedDD α) (w : DD α) (bw m : α) : DD α × α :=
  if scaled then
    (b.ddMul v.E w, b.rnd (b.rnd (b.rnd (b.prod 258 (b.gaPairE v) bw + b.prod 259 m v.bE) + b.prod 260 v.bE bw)
      + b.prod 261 (b.rnd (b.rnd (8 * uu * b.gaPairE v) * m)) k50))
  else (w, bw)

/-- A blade's part, for two parts or more: `e^a W (1/λ)` times `y`. -/
def gaPairBlade (scaled exact : Bool) (v : GaSharedDD α) (i : GaPair α) : DD α × α :=
  let p := b.gaPairTimes scaled v v.W v.bW v.Wmax
  let m := if scaled then b.rnd (b.rnd (b.gaPairE v * v.Wmax) * k50) else v.Wmax
  let l := b.rnd (|v.I.hi| * k50)
  let w := b.ddMul p.1 v.I
  let n := b.rnd (b.rnd (m * l) * k50)
  let bw := b.rnd (b.prod 262 (b.rnd (b.rnd (p.2 + b.prod 263 m v.rL) * l)) k40 + b.prod 264 (8 * uu) n)
  let ay := b.rnd (|i.y.hi| * k50)
  if exact then (b.ddMulOne w i.y.hi, b.rnd (ay * b.rnd (bw + b.prod 265 (8 * uu) n)))
  else (b.ddMul w i.y, b.rnd (ay * b.rnd (bw + b.prod 266 (b.rnd (b.rnd (i.r + 8 * uu) * n)) k50)))

/-- The bound that a part is decided with, twice the one computed. -/
def gaPairFinal (B : α) : α := b.rnd (b.prod 267 (2 * B) k40 + 1 / 2 ^ 500)

/-- `dd_pass`: a part's value and bound, the scalar part's (`none`) or a blade's. -/
def gaPartP (k : GaSet α) (a : Option (DD α × α)) (exact : Bool) (ys : List (GaPair α)) (zExact : Option α)
    (part : Option (GaPair α)) : Option (DD α × α) :=
  let e := b.gaScaleP k a
  match ys, part with
  | [i], none => let v := b.gaPairOne k e i; some (b.gaPairTimes a.isSome v v.C v.bC v.Cmax)
  | [i], some _ => let v := b.gaPairOne k e i; some (b.gaPairTimes a.isSome v v.W v.bW v.Wmax)
  | _, none =>
    let z := b.gaPairZ exact ys zExact
    (b.gaPairMany k e z.1 z.2).map fun v => b.gaPairTimes a.isSome v v.C v.bC v.Cmax
  | _, some i =>
    let z := b.gaPairZ exact ys zExact
    (b.gaPairMany k e z.1 z.2).map fun v => b.gaPairBlade a.isSome exact v i

end Machine
end Libq

end
