import Libq
/-!
The definitions that the proofs are about, run on exact fractions against the results of the C++ (`cases.cpp`), bit for
bit. This is a test of the model, not a proof. It also compares the code's constants with those that the proofs ask for.
-/
open Libq

/-- The nearest integer, a tie to the even one. -/
def toEven (x : ℚ) : ℤ :=
  let f := ⌊x⌋
  if x - f < 1 / 2 ∨ (x - f = 1 / 2 ∧ f % 2 = 0) then f else f + 1

/-- The nearest double, a tie to the even one. -/
def toDouble (x : ℚ) : ℚ := Id.run do
  if x = 0 then return 0
  let a := |x|
  let mut e : ℤ := a.num.natAbs.log2 - a.den.log2
  if a < 2 ^ e then e := e - 1
  let k := max (e - 52) (-1074)
  return toEven (x / 2 ^ k) * 2 ^ k

/-- √x rounded once, from 700 bits past the point: an inexact root lies between two multiples of 2^-700, so rounds as the
middle between them does. -/
def rootDouble (x : ℚ) : ℚ :=
  let n := ⌊x * 4 ^ 700⌋.toNat
  let r := Nat.sqrt n
  if (r * r : ℚ) = x * 4 ^ 700 then toDouble (r / 2 ^ 700) else toDouble ((2 * r + 1) / 2 ^ 701)

/-- What cases.cpp is built with: ties to even, and no fusing. -/
def machine : Machine ℚ := ⟨toDouble, toEven, fun _ => false, rootDouble⟩

/-- `ddExpTable` with its entries computed once. -/
def expTable₁ : Array (DD ℚ) := (Array.range 64).map machine.expTable
def expTable₂ : Array (DD ℚ) := (Array.range 64).map machine.expTable'
def quickAtanTable : Array (DD ℚ) := (Array.range 450).map machine.quickAtanTable
def quickLogTable : Array (DD ℚ) := (Array.range 256).map machine.quickLogTable
def sineTable : Array (DD ℚ) := (Array.range 256).map fun j : ℕ => machine.sinTable (j : ℤ)
/-- The quick kernels: sin (0), cos (1), exp (2), atan (3), log (4), exp2 (5), log2 (6), log10 (7), tan (8), asinh (9),
acosh (10), atanh (11), asin (12) and acos (13). -/
def quickPartsOf (fn : ℤ) (x : ℚ) : QuickParts ℚ :=
  let log := machine.quickLogPartsWith (quickLogTable[·]!)
  match fn with
  | 2 => machine.quickExpPartsWith (expTable₁[·]!) (expTable₂[·]!) x
  | 3 => machine.quickAtanPartsWith (quickAtanTable[·]!) x
  | 4 => log x
  | 5 => machine.quickExp2PartsWith (expTable₁[·]!) (expTable₂[·]!) x
  | 6 => machine.quickLogBOf (machine.ddLogE false) (log x)
  | 7 => machine.quickLogBOf (machine.ddLogE true) (log x)
  | 8 => machine.quickTanParts x
  | 9 => machine.quickAsinhWith (quickLogTable[·]!) x
  | 10 => machine.quickAcoshWith (quickLogTable[·]!) x
  | 11 => machine.quickAtanhWith (quickLogTable[·]!) x
  | 12 => machine.quickArcWith (fun j => sineTable[(j % 256).toNat]!) false x
  | 13 => machine.quickArcWith (fun j => sineTable[(j % 256).toNat]!) true x
  | _ => machine.quickTrigParts (fn = 1) x
/-- What their theorems ask of the code's bound (at 0, for those that grow with |x|), and the error in `parts_answer`. -/
def quickLeast : ℤ → ℚ
  | 3 => 3 / 10 ^ 22 | 4 => 13 / 10 ^ 21 | 6 => 19 / 10 ^ 21 | 7 => 6 / 10 ^ 21 | 8 => 12 / 10 ^ 20
  | 9 | 10 | 11 => 14 / 10 ^ 21 | 12 | 13 => 15 / 10 ^ 22 | _ => 6 / 10 ^ 20
def quickError (x : ℚ) : ℤ → ℚ
  | 3 => 31 / 10 ^ 23 | 4 => 26 / 10 ^ 22 | 6 => 11 / 10 ^ 21 | 7 => 34 / 10 ^ 22
  | 9 | 10 | 11 => 5 / 10 ^ 21 | 12 | 13 => 145 / 10 ^ 23 | _ => 77 / 10 ^ 21 + 31 / 10 ^ 22 * max 1 |x|
def expTables (k : ℤ) : DD ℚ := machine.ddMul expTable₁[(k / 64 % 64).toNat]! expTable₂[(k % 64).toNat]!

def parseInt (s : String) : ℤ := Id.run do
  let neg := s.startsWith "-"
  let s := if neg then (s.drop 1).toString else s
  let mut n : ℕ := 0
  if s.startsWith "0x" then
    for c in (s.drop 2).toString.toList do
      n := 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)
  else n := s.toNat!
  return if neg then -n else n

def parseDouble (s : String) : ℚ :=
  let n := s.toNat!
  let e : ℤ := (n / 2 ^ 52 % 2 ^ 11 : ℕ)
  let m : ℤ := (n % 2 ^ 52 : ℕ)
  let v : ℚ := if e = 0 then m * 2 ^ (-1074 : ℤ) else (2 ^ 52 + m) * 2 ^ (e - 1075)
  if n ≥ 2 ^ 63 then -v else v

def modes : Array Mode := #[.trunc, .nearest, .floor, .ceil, .halfEven]
def policies : Array Policy := #[.clamp, .wrap, .report]

/-- The output in fields 1 to 6. -/
def parseOut (f : Array String) : Option Out :=
  let p := (parseInt f[2]!).toNat; let q := (parseInt f[3]!).toNat
  let first := parseInt f[4]!; let last := parseInt f[5]!
  if h : 0 < p ∧ 0 < q ∧ first ≤ last then
    some ⟨p, q, h.1, h.2.1, first, last, h.2.2, modes[f[1]!.toNat!]?.getD .floor, policies[f[6]!.toNat!]?.getD .report⟩
  else none

/-- What a tier stores for a decided index: a slot, or nothing. -/
def slot (o : Out) (j : Option ℤ) : Option ℤ :=
  match j.bind (o.finish false) with
  | some (.slot j) => some j
  | _ => none

/-- `start_bits`: the bits that resolve the notch, and 8 more. -/
def startBits (o : Out) : ℕ := (max (max ((o.q.size : ℤ) - o.p.size + 2) 0 + 8) 16).toNat
/-- `decide` alone, which gives what `decide_fast` gives where that applies. -/
def noQuick (o : Out) : ℕ → Quick := fun _ => ⟨false, 1, o.q, 0⟩

/-- What the tiers store of an exact result. -/
def exactSlot (o : Out) (v : Option ℚ) : Option ℤ :=
  match v.map fun r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p)) with
  | some (.slot j) => some j
  | _ => none

/-- The input in fields `i` to `i + 4`, and how `dd_read` reads it. -/
def parseReading (f : Array String) (i : ℕ) : DdReading × ℚ :=
  let z (k : ℕ) : ℤ := parseInt f[i + k]!
  let p := (z 2).toNat; let q := (z 3).toNat
  match z 0 with
  | 0 => (.exact, z 4 * p / q)
  | 1 => (.ratio (z 2) q, z 2 / q)
  | _ => (.index (z 1).toNat p q (z 4), z 4 * p / q)

/-- `DdConsts`, and the start precision that the integer path needs against the notch. -/
def ddConsts (o : Out) (lo hi margin : ℚ) (W : ℕ) : Bool :=
  let most := Machine.ddMost lo hi
  let ε : ℚ := if o.Dyadic then 0 else most / 2 ^ 100
  o.p < 2 ^ 256 ∧ o.q < 2 ^ 256 ∧ lo + 256 ≤ o.first ∧ o.last + 256 ≤ hi ∧ most ≤ 2 ^ 95
    ∧ 99 / 100 * (ε + (most * u + 2) * (2 * u)) ≤ margin ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p

/-- The constants of the hyperbolics' double-double bounds: 36·U² and 1 + 2^-40. -/
def hypC : ℚ := 36 / 2 ^ 106
def hypK : ℚ := 1 + 1 / 2 ^ 40

/-- What `TanSize` asks of the code's constants, and `tan_determinism` of the output's ends. -/
def tanSizes (NS NC : ℕ) (Rel AbsX : ℚ) : Bool :=
  3 ≤ NS ∧ NS ≤ 9 ∧ 3 ≤ NC ∧ NC ≤ 10 ∧ tanRel NS NC ≤ 1001 / 1000 * Rel ∧ 12 / 10 / 2 ^ 109 ≤ AbsX
def tanEnds (o : Out) (KMax : ℕ) : Bool :=
  (o.last + 1) * o.p ≤ 2 ^ KMax * o.q ∧ -(2 ^ KMax * o.q : ℤ) ≤ (o.first - 1) * o.p

/-- What `PowSize` asks of the code's constants. -/
def powSizes (fine : Bool) (N M : ℕ) (ERel YRel : ℚ) : Bool :=
  4 ≤ N ∧ N ≤ 13 ∧ 2 ≤ M ∧ M ≤ 9 ∧ (if fine then expRelLo N else expRel N) ≤ 1001 / 1000 * ERel
    ∧ powYRel fine M ≤ 1001 / 1000 * YRel ∧ YRel ≤ 1 / 2 ^ 20
/-- What `pow_determinism` and `powBase_determinism` ask of what the code derives from the grids. -/
def powGrids (o : Out) (KMax W bits : ℕ) (x : ℚ) : Bool :=
  o.q * 2 ^ 9 ≤ 2 ^ W * o.p ∧ (o.last + 1) * o.p ≤ 2 ^ KMax * o.q ∧ W ≤ 1024 ∧ KMax ≤ 2048 ∧ 1 ≤ bits ∧ bits ≤ 2048
    ∧ 1 ≤ x * 2 ^ bits ∧ x ≤ 2 ^ bits ∧ 1 ≤ x * 2 ^ 64 ∧ x ≤ 2 ^ 64
/-- The integer path's slot for x^e: exact, from the first precision that decides, or the guess. -/
def powSlot (o : Out) (Mag KMax bits PL W extra : ℕ) (x e : ℚ) : Stored :=
  match exactPow PL x e with
  | some r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p))
  | none => o.escalate (steps (powCore Mag KMax bits x e) (noQuick o) (precisions W extra))
/-- The double that the first tier reads, and `input_rel`. -/
def fpRead (r : DdReading × ℚ) : ℚ × ℚ :=
  match r.1 with
  | .index _ p q j => (machine.inputDouble p q j, 1 / 2 ^ 50)
  | _ => (r.2, 0)
/-- The double-double tier's decision onto `o` from fields 7 to 11, with the lean set first where the code has it so, for a
value and a bound where the set answers; and its constants in fields 12 to 18 against what `DdExpSize` and `DdLogSize` ask. -/
def powDd (o : Out) (f : Array String) (one : Bool → Option (DD ℚ × ℚ)) (quick exact : Option ℤ := none) (qu : Bool := false) :
    Option ℤ × Bool :=
  let d (i : ℕ) : ℚ := parseDouble f[i]!
  let j (full : Bool) : Option ℤ := match one full with
    | some (v, bound) => match machine.ddAnswer o false (d 9) (d 10) (d 11) v bound with
      | some (.slot j) => some j
      | _ => none
    | none => none
  (quick <|> (if f[7]! = "1" ∧ !qu then j false else none) <|> exact <|> j true,
    ddConsts o (d 9) (d 10) (d 11) (parseInt f[8]!).toNat
      ∧ 2603 / 10 ^ 11 * u ≤ d 12 ∧ 1941 / 100 / 2 ^ 106 ≤ d 13 ∧ 3 / 2 ^ 106 ≤ d 14 ∧ d 12 ≤ 1 / 10 ^ 6 ∧ d 13 ≤ 1 / 10 ^ 6
      ∧ d 14 ≤ 1 / 10 ^ 9 ∧ 126 / 10 ^ 9 * u ≤ d 15 ∧ 21 / 2 ^ 106 ≤ d 16 ∧ 83 / 10 / 2 ^ 106 ≤ d 17 ∧ 113 / 10 / 2 ^ 106 ≤ d 18
      ∧ d 15 ≤ 1 / 2 ^ 74 ∧ d 16 ≤ 1 / 2 ^ 100 ∧ d 17 ≤ 1 / 2 ^ 74 ∧ d 18 ≤ 1 / 2 ^ 100)

/-- What `AsinSize` asks of the code's constants. -/
def asinSizes (N : ℕ) (Rel AcosRel : ℚ) : Bool :=
  3 ≤ N ∧ N ≤ 14 ∧ asinLoRel N ≤ 1001 / 1000 * Rel ∧ asinHiRel N ≤ 1001 / 1000 * Rel
    ∧ asinAcosRel N ≤ 1001 / 1000 * AcosRel ∧ Rel ≤ 1 / 10000 ∧ AcosRel ≤ 1 / 10000

/-- What `AtanSize` asks of the code's constants. -/
def atanSizes (N : ℕ) (Rel Abs Rel2 Abs2 : ℚ) : Bool :=
  2 ≤ N ∧ N ≤ 11 ∧ atanRel N ≤ 1001 / 1000 * Rel ∧ atanAbs N ≤ 1001 / 1000 * Abs
    ∧ atanRel N + u ≤ 1001 / 1000 * Rel2 ∧ atanAbs N + 161 / 100 * u ≤ 1001 / 1000 * Abs2 ∧ Rel ≤ 1 / 100 ∧ Rel2 ≤ 1 / 100

/-- `pi_arc_core`'s radian core of asin (0), acos (1), atan (2) or atan2 (3), the inputs as held; and θ/π where
`half_turns` knows it. -/
def arcRunOf (fn yn yd xn xd : ℤ) : ℕ → Approx :=
  if fn = 0 then arcsinCore false (mkRat xn xd.toNat) else if fn = 1 then arcsinCore true (mkRat xn xd.toNat)
  else if fn = 2 then atanCore xn xd else atan2Core yn yd xn xd
def arcHalfOf (fn : ℤ) (y x : ℚ) : Option ℚ :=
  if fn = 0 then arcHalf false x else if fn = 1 then arcHalf true x else if fn = 2 then atanHalf x else atan2Half y x
/-- What `ArcUnit` asks of the unit's n/d and `pi_arc_facts`' Amp and Down. -/
def arcUnitOk (Amp Down N D : ℕ) : Bool :=
  0 < N ∧ 0 < D ∧ N < 2 ^ 53 ∧ D < N * 2 ^ Amp ∧ D * 2 ^ Down < N * 2 ^ (Amp + 1) ∧ N < D * 2 ^ (Down + 1) ∧ Amp ≤ 40

/-- A set of kernels for exp of a multivector, and what `GaExpPair.lean` asks of its constants. -/
def gaSet (full : Bool) (Rel RelX Abs Red : ℚ) : GaSet ℚ :=
  ⟨machine.expOf (if full then machine.fullExpCore else machine.leanExpCore) expTables,
    if full then machine.fullTrig else machine.leanTrig, Rel, RelX, Abs, Red⟩
def gaSetOk (full : Bool) (Rel RelX Abs Red : ℚ) : Bool :=
  (if full then 1941 / 100 / 2 ^ 106 ≤ Rel ∧ 3 / 2 ^ 106 ≤ RelX ∧ 183 / 2 ^ 106 ≤ Abs
    else 2603 / 10 ^ 11 * u ≤ Rel ∧ RelX = 0 ∧ 412 / 10 ^ 24 ≤ Abs)
    ∧ 302 / 100 / 2 ^ 106 ≤ Red ∧ Rel ≤ 1 / 10 ^ 6 ∧ RelX ≤ 1 / 10 ^ 9 ∧ Abs ≤ 1 / 10 ^ 6 ∧ Red ≤ 1 / 10 ^ 20

def check (f : Array String) : Bool := Id.run do
  let d (i : ℕ) : ℚ := parseDouble f[i]!
  let z (i : ℕ) : ℤ := parseInt f[i]!
  let opt (i : ℕ) : Option ℤ := if f[i]! = "-" then none else some (z i)
  match f[0]! with
  | "K" =>
    let c : Option ℚ := match f[1]! with
      | "two_over_pi" => twoOverPi | "pi_half" => piHalfHi | "half_pi_lo" => piHalfLo
      | "log2e" => log2e | "ln2_hi" => ln2Hi | "ln2_lo" => ln2Lo | "sqrt_half" => sqrtHalf
      | "inv_pi_by_128" => invPi128 | "pi_0" => piPart 0 | "pi_1" => piPart 1 | "pi_2" => piPart 2 | "pi_3" => piPart 3
      | "inv_ln2_by_4096" => invLn4096 | "ln2_0" => lnPart 0 | "ln2_1" => lnPart 1 | "ln2_2" => lnPart 2 | "third" => thirdHi | "third_lo" => thirdLo
      | "pi_double" => piDouble | "pi_sixth" => piSixth | "inv_sqrt3" => invSqrt3 | "tan_pi12" => tanPi12
      | _ => none
    return c = some (d 2)
  | "M" =>
    let g := (if f[1]! = "exp" then expFit else if f[1]! = "atan" then atanFit else if f[1]! = "asin" then asinFit
      else atanhFit) (z 2).toNat
    let c := (f.toList.drop 3).map parseDouble
    return g.poly ++ [dyadic g.err] = c ∧ g.coef.length = (z 2).toNat
  | "B" =>
    let i := (z 2).toNat
    let v : Option (DD ℚ) := match f[1]! with
      | "ln2" => machine.ddLn2 | "inv" => machine.ddInv i | "exp" => expTable₁[i]! | "exp'" => expTable₂[i]!
      | "sin" => machine.sinTable i | "log" => machine.logTable i | "cbrt" => machine.cbrtTable i
      | "cbrt2" => machine.cbrtTable2 i | "cbrt_point" => some ⟨cbrtNum i / 2 ^ 11, 0⟩
      | "quick_atan" => quickAtanTable[i]? | "quick_atan_point" => some ⟨atanPoint i, 0⟩
      | "quick_log" => quickLogTable[i]? | "quick_log_factor" => some ⟨quickLogNum i / 256, 0⟩
      | "quick_asin_step" => (quickAsinStep[i]?).map fun k => ⟨k, 0⟩
      | "quick_log_ln2" => some ⟨quickLn2Hi, quickLn2Lo⟩ | "quick_exp2_ln2" => some ⟨ln2Double, 0⟩
      | "angle" => machine.angleTable (i / 65) (i % 65) | "pi_step" => some machine.ddPiStep
      | _ => none
    return v.map (fun v => (v.hi, v.lo)) = some (d 3, d 4)
  | "A" =>
    let x : DD ℚ := ⟨d 2, d 3⟩; let y : DD ℚ := ⟨d 4, d 5⟩
    let v : Option (DD ℚ) := match f[1]! with
      | "two_sum" => machine.twoSum x.hi y.hi | "fast_two_sum" => machine.fastTwoSum x.hi y.hi
      | "two_prod" => machine.twoProd x.hi y.hi | "add" => machine.ddAdd x y | "add_one" => machine.ddAddOne x y.hi
      | "add_big" => machine.ddAddBig x y | "add_big_one" => machine.ddAddBigOne x y.hi | "mul" => machine.ddMul x y
      | "mul_one" => machine.ddMulOne x y.hi | "sqr" => machine.ddSqr x | "div" => machine.ddDiv x y
      | _ => none
    return v.map (fun v => (v.hi, v.lo)) = some (d 6, d 7)
  | "S" =>
    let full := z 1 = 1; let cosine := z 2 = 1
    let x : DD ℚ := ⟨d 3, d 4⟩
    let v := if full then machine.fullTrig cosine x else machine.leanTrig cosine x
    return v.hi = d 5 ∧ v.lo = d 6 ∧ machine.ddTrigBound (d 7) (d 8) x.hi = d 9
      ∧ (if full then 183 / 2 ^ 106 else 412 / 10 ^ 24) ≤ d 7 ∧ 302 / 100 / 2 ^ 106 ≤ d 8 -- what the proofs ask for
  | "quick" => -- the quick kernels, and what their theorems ask of the bounds
    let fn := z 1
    let v := quickPartsOf fn (d 2)
    return v.p = d 3 ∧ v.a = d 4 ∧ v.e = d 5 ∧ v.r = d 6 ∧ d 7 = v.p ∧ d 8 = machine.rnd (v.a * v.e + v.r)
      ∧ quickLeast fn ≤ d 9
      ∧ (fn < 2 → 31 / 10 ^ 22 ≤ d 10) ∧ (fn = 8 → 32 / 10 ^ 22 ≤ d 10)
  | "ga_quick" => -- the quick pass of a multivector's exp
    let n := (z 1).toNat
    let a : Option ℚ := if z 2 = 1 then some (d 3) else none
    let y := ((List.range n).map fun j => d (4 + j))
    let E := (a.map (quickPartsOf 2)).map machine.pairOf
    let S := machine.quickSquares y
    let (l, i) := machine.sqrtInv S
    let scale (v : QuickParts ℚ) : QuickParts ℚ := match E with
      | some e => machine.quickTimes e (machine.pairOf v)
      | none => v
    let trig (cosine : Bool) : QuickParts ℚ :=
      if n = 1 then machine.quickTrigParts cosine (d 4) else machine.gaQuickTrig cosine l
    let sine := scale (trig false)
    let blade (x : ℚ) : QuickParts ℚ :=
      if n = 1 then sine else machine.quickTimesTight (machine.quickRatio x i) (machine.pairOf sine)
    let eq (v : QuickParts ℚ) (k : ℕ) : Bool := v.p = d k ∧ v.a = d (k + 1) ∧ v.e = d (k + 2) ∧ v.r = d (k + 3)
    return (n = 1 ∨ (S.hi = d 7 ∧ S.lo = d 8)) ∧ (E.map (·.hi)).getD 1 = d 9 ∧ eq (scale (trig true)) 10
      ∧ (List.range n).all fun j => eq (blade (d (4 + j))) (14 + 4 * j)
  | "ga_fp" => -- the shared values of exp's double tier for a multivector
    let k : GaSizes ℚ := ⟨(z 1).toNat, (z 2).toNat, (z 3).toNat, (z 4).toNat, (z 5).toNat, d 6, d 7, d 8, d 9, d 10⟩
    let e := machine.gaScaleD k (if z 11 = 1 then some (d 12, d 13) else none)
    let n := (z 16).toNat
    let ys := (List.range n).map fun j => (⟨z (17 + 3 * j), d (18 + 3 * j), d (19 + 3 * j)⟩ : GaInput ℚ)
    let v := match ys with
      | [i] => machine.gaSharedOne k e i
      | _ => let t := machine.gaZ ys (if z 14 = 1 then some (d 15) else none); machine.gaSharedMany k e t.1 t.2
    let w := 17 + 3 * n
    return k.Ok ∧ [v.E, v.bE, v.C, v.bC, v.S, v.bS, v.SY, v.bSY, v.Cmax, v.Smax] =
      (List.range 10).map fun j => d (w + j)
  | "ga_pass" => -- the parts that exp's double tier decides
    let some o := parseOut f | return false
    let k : GaSizes ℚ := ⟨(z 7).toNat, (z 8).toNat, (z 9).toNat, (z 10).toNat, (z 11).toNat,
      d 12, d 13, d 14, d 15, d 16⟩
    let a := if z 17 = 1 then some (d 18, d 19) else none
    let n := (z 22).toNat
    let ys := (List.range n).map fun j => (⟨z (23 + 3 * j), d (24 + 3 * j), d (25 + 3 * j)⟩ : GaInput ℚ)
    let w := 23 + 3 * n
    return k.Ok ∧ (List.range (z w).toNat).all fun p =>
      let part := if z (w + 1 + 3 * p) < 0 then none else ys[(z (w + 1 + 3 * p)).toNat]?
      let v := machine.gaPartD k a ys (if z 20 = 1 then some (d 21) else none) part
      slot o (machine.fpDecide o (z (w + 2 + 3 * p) * v.1) (machine.gaFinal v.2)) = opt (w + 3 + 3 * p)
  | "ga_pair" => -- the shared values of exp's pair tier for a multivector
    let k : GaSet ℚ := gaSet (z 1 = 1) (d 2) (d 3) (d 4) (d 5)
    let a := if z 6 = 1 then some ((⟨d 7, d 8⟩ : DD ℚ), d 9) else none
    let e := machine.gaScaleP k a
    let n := (z 13).toNat
    let ys := (List.range n).map fun j =>
      (⟨z (14 + 4 * j), ⟨d (15 + 4 * j), d (16 + 4 * j)⟩, d (17 + 4 * j)⟩ : GaPair ℚ)
    let v := match ys with
      | [i] => some (machine.gaPairOne k e i)
      | _ => let t := machine.gaPairZ (z 10 = 1) ys (if z 11 = 1 then some (d 12) else none);
        machine.gaPairMany k e t.1 t.2
    let w := 14 + 4 * n
    let same : Bool := match v with
      | none => z w = 0
      | some v => z w = 1 ∧ [v.E.hi, v.E.lo, v.C.hi, v.C.lo, v.W.hi, v.W.lo,
        v.I.hi, v.I.lo, v.bE, v.bC, v.bW, v.rL, v.Cmax, v.Wmax]
          = (List.range 14).map fun j => d (w + 1 + j)
    return gaSetOk (z 1 = 1) (d 2) (d 3) (d 4) (d 5) ∧ same
  | "ga_pair_pass" => -- the parts that exp's pair tier decides
    let some o := parseOut f | return false
    let k : GaSet ℚ := gaSet (z 10 = 1) (d 11) (d 12) (d 13) (d 14)
    let a := if z 15 = 1 then some ((⟨d 16, d 17⟩ : DD ℚ), d 18) else none
    let n := (z 22).toNat
    let ys := (List.range n).map fun j =>
      (⟨z (23 + 4 * j), ⟨d (24 + 4 * j), d (25 + 4 * j)⟩, d (26 + 4 * j)⟩ : GaPair ℚ)
    let w := 23 + 4 * n
    return (List.range (z w).toNat).all fun p =>
      let part := if z (w + 1 + 3 * p) < 0 then none else ys[(z (w + 1 + 3 * p)).toNat]?
      let v := machine.gaPartP k a (z 19 = 1) ys (if z 20 = 1 then some (d 21) else none) part
      let j : Option ℤ := v.bind fun v =>
        match machine.ddAnswer o false (d 7) (d 8) (d 9) (if z (w + 2 + 3 * p) < 0 then Machine.ddNeg v.1 else v.1)
            (machine.gaPairFinal v.2) with
        | some (.slot j) => some j
        | _ => none
      j = opt (w + 3 + 3 * p)
  | "ga_log" => -- the quick passes of a multivector's log and sqrt
    let n := (z 1).toNat
    let s := d 2
    let y := ((List.range n).map fun j => d (3 + j))
    let q := machine.quickSquares (y ++ [s])
    let Z := machine.quickSquares y
    let (l, i) : DD ℚ × DD ℚ := if n = 1 then (⟨d 3, 0⟩, ⟨1, 0⟩) else machine.sqrtInv Z
    let reach := |machine.rnd (l.hi / s)| ≤ 2 ^ 45
    let theta := machine.gaLogAngleWith (quickAtanTable[·]!) s l q.hi
    let blade (x : ℚ) : QuickParts ℚ :=
      if n = 1 then theta else machine.quickTimesTight (machine.quickRatio x i) (machine.pairOf theta)
    let eq (v : QuickParts ℚ) (k : ℕ) : Bool := v.p = d k ∧ v.a = d (k + 1) ∧ v.e = d (k + 2) ∧ v.r = d (k + 3)
    let same (v : DD ℚ) (k : ℕ) : Bool := v.hi = d k ∧ v.lo = d (k + 1)
    let (w, w') := machine.gaRoots s q
    let (l', i') : DD ℚ × DD ℚ := if n = 1 then (⟨1, 0⟩, ⟨1, 0⟩) else (l, i)
    let m := 15 + 4 * n
    let factor := machine.ddMul i' w
    return same q 6 ∧ (n = 1 ∨ same Z 8) ∧ (reach ↔ z 10 = 1) ∧ eq (machine.gaLogScalarWith (quickLogTable[·]!) q) 11
      ∧ (reach → (List.range n).all fun j => eq (blade (d (3 + j))) (15 + 4 * j))
      ∧ same w m ∧ same w' (m + 2) ∧ same (machine.ddMul l' w') (m + 4)
      ∧ (List.range n).all fun j => same (machine.quickRatio (d (3 + j)) w') (m + 6 + 4 * j)
        ∧ same (machine.quickRatio (d (3 + j)) factor) (m + 8 + 4 * j)
  | "ga_log_bounds" => -- as for ga_bounds; sqrt's, for 2, 3 and 13 squares
    let ok (e b r : ℚ) : Bool := 10003 / 10000 * e ≤ 3 / 2 * b ∧ e ≤ 6 / 5 * b ∧ 502 / 100 * u * r ≤ b
    let root (n : ℕ) (b : ℚ) : Bool := (752 / 1000 * (5001 / 1000 * n ^ 2) + 47) * u ^ 2 ≤ b
    return ok (14 / 10 ^ 22) (d 1) (114 / 10 ^ 7) ∧ ok (15 / 10 ^ 22) (d 2) (2 / 10 ^ 7)
      ∧ root 2 (d 3) ∧ root 3 (d 4) ∧ root 13 (d 5)
  | "ga_bounds" => -- each part's error within 1.5 of the bound, its pair's within 1.2, and its rest's rounding
    let one := z 1 = 1; let scaled := z 2 = 1
    let M := max 1 (d 3)
    let (scalar, blade) : ℚ × ℚ :=
      if one then
        let e := if scaled then 202 / 10 ^ 21 + 32 / 10 ^ 22 * M else 77 / 10 ^ 21 + 31 / 10 ^ 22 * M
        (e, e)
      else if scaled then (203 / 10 ^ 21 + 121 / 10 ^ 22 * M, 28 / 10 ^ 20 + 121 / 10 ^ 22 * M)
      else (78 / 10 ^ 21 + 12 / 10 ^ 21 * M, 155 / 10 ^ 21 + 12 / 10 ^ 21 * M)
    let rest (v : Bool) : ℚ := if scaled ∨ (v ∧ ¬one) then 166 / 10 ^ 6 else 762 / 10 ^ 7
    let pair (e : ℚ) : ℚ := if one ∧ ¬scaled then 6 / 10 ^ 20 + 31 / 10 ^ 22 * M else e -- quickTrig_err
    let ok (e b r : ℚ) : Bool := 10003 / 10000 * e ≤ 3 / 2 * b ∧ pair e ≤ 6 / 5 * b ∧ 502 / 100 * u * r ≤ b
    return ok scalar (d 4) (rest false) ∧ ok blade (d 5) (rest true)
  | "quick_pow" =>
    let x := d 1; let e := d 2
    let v := machine.quickPowWith (quickLogTable[·]!) (expTable₁[·]!) (expTable₂[·]!) x e
    return v.p = d 3 ∧ v.a = d 4 ∧ v.e = d 5 ∧ v.r = d 6
      ∧ machine.quickPowY e (machine.quickLogPartsWith (quickLogTable[·]!) x) = d 7
  | "exact_cbrt" => -- the candidate from the float root, whose square has to be a double
    let x := d 1; let c := d 2
    let t := toDouble (c * (2 ^ 33 + 2))
    let y := toDouble (t - toDouble (t - c))
    return toDouble (y * y) = y * y ∧ machine.doubleCbrt y x = if f[3]! = "-" then none else some (d 3)
  | "exact_hypot" => return machine.doubleHypot (d 1) (d 2) = if f[3]! = "-" then none else some (d 3)
  | "exact_pow" => return machine.doublePow (d 1) (d 2) = if f[3]! = "-" then none else some (d 3)
  | "parts" =>
    let some o := parseOut f | return false
    return slot o (machine.partsDecide o false (o.q / o.p) (d 7) ⟨d 8, d 9, d 10, d 11⟩) = opt 12
  | "quick_try" =>
    let some o := parseOut f | return false
    let fn := z 7; let inRange := z 8 = 1
    let x := d 16
    let stored (s : Option Stored) : Option ℤ := match s with
      | some (.slot j) => some j
      | _ => none
    let X : DD ℚ := ⟨x, 0⟩
    let (v, bound, w, boundW) : QuickParts ℚ × (ℚ → ℚ) × DD ℚ × ℚ :=
      if fn = 2 then
        let w := machine.expOf machine.fullExpCore expTables X
        (quickPartsOf 2 x, machine.ddExpBound (d 13) 0 x, w, machine.ddExpBound (d 14) (d 15) x w.hi)
      else if fn = 3 then (quickPartsOf 3 x, fun _ => d 13, machine.ddAtan true X, d 14)
      else if fn = 4 then
        let w := machine.fullLog X
        (quickPartsOf 4 x, fun _ => d 13, w, machine.ddLogBound (d 14) (d 15) w.hi)
      else if fn = 5 then
        let w := machine.expOf machine.fullExpCore expTables (machine.ddMul X machine.ddLn2)
        (quickPartsOf 5 x, machine.ddExpBound (d 13) 0 x, w,
          machine.ddExp2Bound (d 14) (d 15) (toDouble (6932 / 10000)) (12 / 2 ^ 106 * (1 + 1 / 2 ^ 40)) x w.hi)
      else if fn = 6 ∨ fn = 7 then
        let w := machine.ddLogB (fn = 7) true X
        let (L, E) : ℚ × ℚ := if fn = 7 then (23026 / 10000, 4343 / 10000) else (6932 / 10000, 14427 / 10000)
        (quickPartsOf fn x, fun _ => d 13, w,
          machine.ddLogBBound (d 14) (d 15) (toDouble L) (toDouble E) (12 / 2 ^ 106 * (1 + 1 / 2 ^ 40)) w.hi)
      else if fn = 8 then
        let w := machine.ddTan true X
        (quickPartsOf 8 x, machine.quickTanBound (d 13), w, machine.ddTanBound (machine.ddTrigBound (d 14) (d 15) x) w.hi)
      else if fn = 9 then
        let w := machine.ddAsinh true X
        (quickPartsOf 9 x, fun _ => d 13, w, machine.ddLogPlus (d 14) (d 15) (toDouble (17 / 2 ^ 106 * (1 + 1 / 2 ^ 40))) w.hi)
      else if fn = 10 then
        let w := machine.ddAcosh true X
        (quickPartsOf 10 x, fun _ => d 13, w, machine.ddLogPlus (d 14) (d 15) (toDouble (23 / 2 ^ 106 * (1 + 1 / 2 ^ 40))) w.hi)
      else if fn = 11 then
        let w := machine.ddAtanh true X
        (quickPartsOf 11 x, fun _ => d 13, w,
          machine.ddAtanhBound (d 14) (d 15) (8 / 2 ^ 106) (12 / 2 ^ 106) (1 + 1 / 2 ^ 40) w.hi)
      else if fn = 12 ∨ fn = 13 then (quickPartsOf fn x, fun _ => d 13, machine.ddArc true (fn = 13) X, d 14)
      else (quickPartsOf fn x, fun _ => d 13, machine.fullTrig (fn = 1) X, machine.ddTrigBound (d 14) (d 15) x)
    let pair : DD ℚ := ⟨v.p, machine.rnd (v.a * v.e + v.r)⟩
    let W := (z 17).toNat; let KMax := (z 18).toNat
    let parts := z 19 = 1
    let F : ℚ := o.q / o.p
    let exps : Bool := fn = 2 ∨ fn = 5
    let limit := if exps then machine.expPartsLimit (d 20) v.p else if fn = 8 then machine.quickTanLimit (d 13) F v.p else d 20
    let far (T t : ℚ) : Bool := fn = 8 ∧ 1 / 2 ^ 32 < machine.ddTanReach T t -- where tan has no bound
    let quickFar := far (d 13) v.p
    let quick := if quickFar then none else stored (machine.ddAnswer o inRange (d 9) (d 10) (d 12) (machine.quickPair o pair) (bound pair.hi))
    let i := (w.hi + w.lo) * F
    let inParts := if quickFar then none else stored (machine.partsAnswer o inRange limit v)
    return ((if parts then inParts <|> (if inRange then none else quick) else quick)
        <|> (if far (machine.ddTrigBound (d 14) (d 15) x) w.hi then none
          else stored (machine.ddAnswer o inRange (d 9) (d 10) (d 11) w boundW))) = opt 21
      ∧ ddConsts o (d 9) (d 10) (d 11) W -- and what the theorems ask of the quick kernels:
      ∧ (if o.Dyadic then 99 / 100 * (4 * u) ≤ d 12 else ddConsts o (d 9) (d 10) (d 12) W)
      ∧ quickLeast fn + (if fn < 2 then 31 / 10 ^ 22 * max 1 |x| else if fn = 8 then 32 / 10 ^ 22 * max 1 |x| else 0) ≤ d 13
      ∧ (parts ↔ (o.Dyadic : Prop)) ∧ (parts → if exps then F ≤ 2 ^ 128 ∧ 899 / 10 ^ 22 * F ≤ d 20
        else fn = 8 ∨ limit ≤ 1 / 2 - 10002 / 10000 * (quickError x fn * F) - 101 / 100 / 2 ^ 41)
      ∧ (parts → |d 9| ≤ 5 / 4 * 2 ^ 62 ∧ |d 10| ≤ 5 / 4 * 2 ^ 62 ∧ |(v.a * v.e + v.r) * F| ≤ 2 ^ 50 ∨ 5 / 4 * 2 ^ 62 < |v.p * F|)
      ∧ (inRange → o.first - boundW * F ≤ i ∧ i ≤ o.last + boundW * F)
      ∧ (fn = 3 → |x| ≤ 2 ^ 45) ∧ (fn = 4 ∨ fn = 6 ∨ fn = 7 → 1 / 2 ^ 64 ≤ x ∧ x ≤ 2 ^ 64)
      ∧ (exps → (o.last + 1) * o.p ≤ 2 ^ KMax * o.q ∧ W ≤ 2 ^ 20 ∧ KMax ≤ 2 ^ 20) ∧ (fn = 8 → tanEnds o KMax)
  | "P" =>
    let full := z 1 = 1
    let x : DD ℚ := ⟨d 2, d 3⟩
    let v := machine.expOf (if full then machine.fullExpCore else machine.leanExpCore) expTables x
    return v.hi = d 4 ∧ v.lo = d 5 ∧ machine.ddExpBound (d 6) (d 7) x.hi v.hi = d 8 -- and what the proofs ask for:
      ∧ if full then 1941 / 100 / 2 ^ 106 ≤ d 6 ∧ 303 / 101 / 2 ^ 106 ≤ d 7
        else 2603 / 10 ^ 11 * u ≤ d 6 ∧ d 7 = 0
  | "Q" =>
    let full := z 1 = 1
    let x : DD ℚ := ⟨d 2, d 3⟩
    let v := if full then machine.fullLog x else machine.leanLog x
    return v.hi = d 4 ∧ v.lo = d 5 ∧ machine.ddLogBound (d 6) (d 7) v.hi = d 8 -- and what the proofs ask for:
      ∧ if full then 83 / 10 / 2 ^ 106 ≤ d 6 ∧ 113 / 10 / 2 ^ 106 ≤ d 7 else 126 / 10 ^ 9 * u ≤ d 6 ∧ 21 / 2 ^ 106 ≤ d 7
  | "Y" =>
    let (rd, x) := parseReading f 1
    let v := machine.ddRead x rd
    return v.hi = d 6 ∧ v.lo = d 7
  | "Z" =>
    let some o := parseOut f | return false
    let fn := z 7; let inRange := z 8 = 1
    let (rd, x) := parseReading f 17
    let X := machine.ddRead x rd
    let value (full : Bool) : DD ℚ :=
      if fn = 0 ∨ fn = 1 then (if full then machine.fullTrig (fn = 1) X else machine.leanTrig (fn = 1) X)
      else if fn = 2 then machine.expOf (if full then machine.fullExpCore else machine.leanExpCore) expTables X
      else if fn = 4 then
        let y := machine.ddMul X machine.ddLn2
        machine.expOf (if full then machine.fullExpCore else machine.leanExpCore) expTables y
      else if fn = 3 then (if full then machine.fullLog X else machine.leanLog X)
      else if 7 ≤ fn then
        let exp := machine.expOf (if full then machine.fullExpCore else machine.leanExpCore) expTables
        if fn = 9 then machine.ddTanh exp X else machine.ddHyp exp (fn = 8) X
      else machine.ddLogB (fn = 6) full X
    let bound (full : Bool) : ℚ :=
      let a := if full then d 15 else d 13; let c := if full then d 16 else d 14
      let v := (value full).hi
      let (base, slope) := if fn = 0 ∨ fn = 1 then (machine.ddTrigBound a c X.hi, 1)
        else if fn = 2 then (machine.ddExpBound a c X.hi v, |v|)
        else if fn = 4 then (machine.ddExp2Bound a c (toDouble (6932 / 10000)) (12 / 2 ^ 106 * (1 + 1 / 2 ^ 40)) X.hi v, |v|)
        else if fn = 3 then (machine.ddLogBound a c v, machine.rnd (1 / |X.hi|))
        else if fn = 9 then (machine.ddTanhBound a c hypC hypK X.hi, 1)
        else if 7 ≤ fn then (machine.ddHypBound (fn = 8) a c hypC hypK X.hi v, machine.rnd (|v| + 1))
        else
          let (L, E) : ℚ × ℚ := if fn = 6 then (23026 / 10000, 4343 / 10000) else (6932 / 10000, 14427 / 10000)
          (machine.ddLogBBound a c (toDouble L) (toDouble E) (12 / 2 ^ 106 * (1 + 1 / 2 ^ 40)) v,
            machine.rnd ((if fn = 6 then 1 else 3 / 2) / |X.hi|))
      machine.ddInputBound rd base X.hi slope
    let one (full : Bool) : Option ℤ :=
      match machine.ddAnswer o inRange (d 10) (d 11) (d 12) (value full) (bound full) with
      | some (.slot j) => some j
      | _ => none
    let j := (if z 9 = 1 then one false else none) <|> one true
    let W := (z 24).toNat; let KMax := (z 25).toNat
    return bound false = d 22 ∧ bound true = d 23 ∧ j = opt 26
      ∧ ddConsts o (d 10) (d 11) (d 12) W -- and what the theorems ask for besides:
      ∧ (inRange → o.first * o.p ≤ -(o.q : ℤ) ∧ (o.q : ℤ) ≤ o.last * o.p)
      ∧ (fn = 5 ∨ fn = 6 → -- DdLogBSize.hL and hE, with ln B from the integer path
        let ten : Bool := fn = 6
        let l : ℚ := lnBQ ten 100 / 2 ^ 100
        let (L, E) : ℚ × ℚ := if ten then (23026 / 10000, 4343 / 10000) else (6932 / 10000, 14427 / 10000)
        1000005 / 1000000 * (l + 1 / 2 ^ 100) ≤ toDouble L ∧ 1000001 / 1000000 ≤ toDouble E * (l - 1 / 2 ^ 100))
      ∧ (fn = 3 ∨ fn = 5 ∨ fn = 6 → d 14 ≤ 1 / 10 ^ 9 ∧ d 16 ≤ 1 / 10 ^ 9)
      ∧ (fn = 7 → -(2 ^ KMax * o.q : ℤ) ≤ (o.first - 1) * o.p)
      ∧ (fn = 2 ∨ fn = 4 ∨ fn = 7 ∨ fn = 8 → (o.last + 1) * o.p ≤ 2 ^ KMax * o.q ∧ W ≤ 2 ^ 20 ∧ KMax ≤ 2 ^ 20)
      ∧ (fn = 2 ∨ fn = 4 ∨ 7 ≤ fn → d 13 ≤ 1 / 10 ^ 6 ∧ d 15 ≤ 1 / 10 ^ 6 ∧ d 14 ≤ 1 / 10 ^ 9 ∧ d 16 ≤ 1 / 10 ^ 9)
  | "e" =>
    let N := (z 1).toNat
    let v := machine.exp2Value N (d 3)
    return 4 ≤ N ∧ N ≤ 13 ∧ expRel2 N ≤ 1001 / 1000 * d 2 ∧ v = d 4 ∧ machine.expBound (d 2) v = d 5
  | "l" =>
    let ten := z 1 = 1; let N := (z 2).toNat
    let v := machine.logBValue ten N (d 4)
    return 2 ≤ N ∧ N ≤ 9 ∧ logBRel ten N ≤ 1001 / 1000 * d 3 ∧ v = d 5 ∧ machine.expBound (d 3) |v| = d 6
  | "c" =>
    let N := (z 2).toNat; let NS := (z 3).toNat; let x := d 6
    let R := expRel N
    let t : ℚ := 1001 / 1000
    let (v, bound, ok) : ℚ × ℚ × Bool := match z 1 with -- the value, its bound, and HypSize's conditions
      | 0 => let v := machine.sinhPlain N x
             (v, machine.hypBound (d 4) (d 5) v, R + 2 * u ≤ t * d 4 ∧ R + u ≤ t * d 5)
      | 1 => let v := machine.sinhSharp N NS x
             (v, machine.expBound (d 4) |v|, 6 ≤ NS ∧ NS ≤ 9 ∧ sinhPolyRel NS ≤ t * d 4 ∧ R * 5 / 3 + u * 4 / 3 ≤ t * d 4)
      | 2 => let v := machine.coshValue N x; (v, machine.expBound (d 4) |v|, R + 2 * u ≤ t * d 4)
      | _ => let v := machine.tanhValue N x
             (v, machine.hypBound (d 4) (d 5) v, R + 3 * u ≤ t * d 4 ∧ R ≤ t * d 5)
    return 4 ≤ N ∧ N ≤ 13 ∧ v = d 7 ∧ bound = d 8 ∧ ok
  | "d" =>
    let full := z 1 = 1
    let x : DD ℚ := ⟨d 3, d 4⟩
    let exp := machine.expOf (if full then machine.fullExpCore else machine.leanExpCore) expTables
    let v := if z 2 = 2 then machine.ddTanh exp x else machine.ddHyp exp (z 2 = 1) x
    let bound := if z 2 = 2 then machine.ddTanhBound (d 7) (d 8) hypC hypK x.hi
      else machine.ddHypBound (z 2 = 1) (d 7) (d 8) hypC hypK x.hi v.hi
    return v.hi = d 5 ∧ v.lo = d 6 ∧ bound = d 9
  | "ga_exp" =>
    let MagY := (z 1).toNat; let MagL := (z 2).toNat; let KE := (z 3).toNat; let H := (z 4).toNat
    let a : Option ℚ := if z 5 = 1 then some (mkRat (z 6) (z 7).toNat) else none
    let zz : ℚ := z 8 / z 9
    let y : ℚ := mkRat (z 11) (z 12).toNat
    let part : Option ℚ := if z 10 = 1 then none else some y
    let W := (z 14).toNat
    let e := (gaPart MagY MagL KE H (W + 12 + (KE + H + MagY + 2)) a zz part).2
    let c := gaExpCore MagY MagL KE H a zz part (z 13) e W
    let hyp : Bool := 1 ≤ MagY ∧ 1 ≤ MagL ∧ 2 ≤ H ∧ H ≤ 2000 ∧ 2 ≤ KE ∧ KE ≤ 2000 ∧ (z 13 = 1 ∨ z 13 = -1) ∧ zz ≤ (4 : ℚ) ^ MagL
      ∧ (zz < 0 → -zz * (14427 / 10000 : ℚ) ^ 2 ≤ ((H : ℚ) - 2) ^ 2) ∧ a.all (fun a : ℚ => |a| ≤ 65536 ∧ a * (14427 / 10000) ≤ (KE : ℚ) - 2)
      ∧ |y| ≤ (2 : ℚ) ^ MagY -- what the theorem asks for
    -- the bound is a double in the code: the same to a few parts in 2^50
    return hyp ∧ c.value = z 15 ∧ c.scale = z 16 ∧ |(c.error : ℚ) - z 17| ≤ 1 + c.error / 2 ^ 50
  | "ga_root" | "ga_logc" => -- the integer paths of sqrt and log: G, s, q, z, scalar, y, sign, W, value, scale, error
    let G := (z 1).toNat; let W := (z 13).toNat; let T := W + 12 + G; let sign := z 12
    let s : ℚ := z 2 / z 3; let q : ℚ := z 4 / z 5; let zz : ℚ := z 6 / z 7
    let y : ℚ := mkRat (z 10) (z 11).toNat
    let part : Option ℚ := if z 9 = 1 then none else some y
    let sq := nearDiv (s.num * 2 ^ T) s.den
    if f[0]! = "ga_root" then
      if z 8 = 1 then -- the principal value
        let c := gaRootPrincipal G (-s) sign W
        return c.value = z 14 ∧ c.scale = z 15 ∧ c.error = (z 16).toNat
      let e := (gaRootPart T s q part).2
      let c := gaRootCore G s q part (if part.isNone then 1 else sign) e W
      let w := gaRootW T s q
      let hyp : Bool := 0 ≤ q ∧ 16 < gaTwice T s q ∧ (w : ℚ) ≤ 2 ^ (2 * T) / 100 ∧ gaRootWError T w < w
      return hyp ∧ c.value = z 14 ∧ c.scale = z 15 ∧ |(c.error : ℚ) - z 16| ≤ 1 + c.error / 2 ^ 28
    else
      if z 8 = 1 then
        let c := gaLogPrincipal G sign W
        return c.value = z 14 ∧ c.scale = z 15 ∧ c.error = (z 16).toNat
      let e := match part with
        | none => 0
        | some y => (timesPart (if 0 < zz then gaAngleQ T s zz else gaRapidity T s zz) y).2
      let c := gaLogCore G s q zz part sign e W
      let r := sqrtQ (if 0 < zz then zz else -zz) T
      let a := truncDiv ((sq + r) * 2 ^ T) (sq - r).toNat
      let hyp : Bool := match part with
        | none => 0 < q ∧ T ≤ 2 ^ 14
        | some _ => 3 ≤ r ∧ T ≤ 8192 ∧ (0 < zz ∨ (zz < 0 ∧ 6 ≤ sq - r ∧ quotError T (sq - r) 2 2 a < a))
      return hyp ∧ c.value = z 14 ∧ c.scale = z 15 ∧ |(c.error : ℚ) - z 16| ≤ 1 + c.error / 2 ^ 36
  | "h" =>
    let x := mkRat (z 3) (z 4).toNat; let W := (z 5).toNat
    let a := if z 1 = 2 then tanhCore x W else hypCore (z 1 = 1) (z 2).toNat x W
    return a.value = z 6 ∧ a.scale = z 7 ∧ a.error = (z 8).toNat
  | "j" =>
    let some o := parseOut f | return false
    let cosine := z 7 = 1; let tanh := z 7 = 2
    let KMax := (z 8).toNat; let Mag := (z 9).toNat; let E := (z 10).toNat
    let x : ℚ := mkRat (z 11) (z 12).toNat
    let W := startBits o
    let deep := (z 14).toNat
    let Ws := precisions W (if tanh then max (deepScaled Mag 2886) (3 * (64 * E)) else (if cosine then 2 else 3) * (64 * E))
    let core := if tanh then tanhCore x else hypCore cosine KMax x
    let j := if x = 0 then some (roundedDiv o.mode (if cosine then o.q else 0) o.p) else o.firstSlot (steps core (noQuick o) Ws)
    return z 13 = W ∧ Ws = [W, 2 * W, 4 * W] ++ (if 4 * W < deep then [deep] else [])
      ∧ 1 ≤ E ∧ E ≤ 32 ∧ x.den ≤ 2 ^ (64 * E) ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p -- what the theorems ask for
      ∧ (¬tanh → (o.last + 1) * o.p ≤ 2 ^ KMax * o.q ∧ (¬cosine → -(2 ^ KMax * o.q : ℤ) ≤ (o.first - 1) * o.p))
      ∧ j.map o.store = some (.slot (z 15))
  | "g" =>
    let a := exp2Core (z 1).toNat (mkRat (z 2) (z 3).toNat) (z 4).toNat
    return a.value = z 5 ∧ a.scale = z 6 ∧ a.error = (z 7).toNat
  | "u" =>
    let a := logBCore (z 1 = 1) (z 2).toNat (mkRat (z 3) (z 4).toNat) (z 5).toNat
    return a.value = z 6 ∧ a.scale = z 7 ∧ a.error = (z 8).toNat
  | "w" => return logBExact (z 1 = 1) (mkRat (z 2) (z 3).toNat) = opt 4
  | "I" =>
    let some o := parseOut f | return false
    let Q := (z 8).toNat; let shift := (z 9).toNat
    let a : Approx := ⟨z 10, z 11, (z 12).toNat⟩
    let offset (j : Option ℤ) := j.map (· - o.first)
    return o.q = Q * 2 ^ shift ∧ offset (some (fastIndex o.mode a.value Q o.p (a.scale - shift).toNat)) = opt 13
      ∧ offset (o.decideFast (z 7).toNat Q shift a) = opt 14 ∧ offset (o.decide a) = opt 15
  | "F" =>
    let some o := parseOut f | return false
    return slot o (machine.fpDecide o (d 7) (d 8)) = opt 9
  | "D" =>
    let some o := parseOut f | return false
    let ε : ℚ := if o.Dyadic then 0 else Machine.ddMost (d 7) (d 8) / 2 ^ 100
    let v : DD ℚ := ⟨d 15, d 16⟩
    let t := machine.ddValueIndex o v
    let j : Option ℤ := match machine.ddAnswer o false (d 7) (d 8) (d 9) v (d 11) with
      | some (.slot j) => some j
      | _ => none
    return j = opt 14 ∧ machine.rnd (3 / 2 * (machine.ddFactor o).hi) = d 10 ∧ t.hi = d 12 ∧ t.lo = d 13
      ∧ 99 / 100 * (ε + (Machine.ddMost (d 7) (d 8) * u + 2) * (2 * u)) ≤ d 9 -- DdInput.margin_ge
  | "T" =>
    let NS := (z 1).toNat; let NC := (z 2).toNat
    let v := machine.trig NS NC (z 5) (d 6)
    return 3 ≤ NS ∧ NS ≤ 9 ∧ 3 ≤ NC ∧ NC ≤ 10 -- what trig_proved asks of the constants
      ∧ trigRel NS NC ≤ 1001 / 1000 * d 3 ∧ 12 / 10 / 2 ^ 109 ≤ d 4
      ∧ v = d 7 ∧ machine.trigBound (d 3) (d 4) v (d 6) = d 8
  | "X" => return machine.inputDouble (z 1).toNat (z 2).toNat (z 3) = d 4
  | "C" =>
    if (z 4).toNat ≠ 0 then
      let a := trigCore (z 1).toNat (z 2) (mkRat (z 3) (z 4).toNat) (z 5).toNat
      return a.value = z 6 ∧ a.scale = z 7 ∧ a.error = (z 8).toNat
    return false
  | "R" =>
    let some o := parseOut f | return false
    let cosine := z 7 = 1
    let x : ℚ := mkRat (z 10) (z 11).toNat
    let W := startBits o
    let Ws := precisions W ((if cosine then 2 else 3) * (64 * (z 9).toNat))
    let deep := (z 14).toNat
    let j := if x = 0 then some (roundedDiv o.mode (if cosine then o.q else 0) o.p) 
      else o.firstSlot (steps (trigCore (z 8).toNat (turn cosine) x) (noQuick o) Ws)
    return z 12 = W ∧ z 13 = 4 * W ∧ Ws = [W, 2 * W, 4 * W] ++ (if 4 * W < deep then [deep] else [])
      ∧ |x| ≤ 2 ^ (z 8).toNat ∧ j.map o.store = some (.slot (z 15))
  | "E" =>
    let N := (z 1).toNat
    let v := machine.expValue N (d 3)
    return 4 ≤ N ∧ N ≤ 13 ∧ expRel N ≤ 1001 / 1000 * d 2 ∧ v = d 4 ∧ machine.expBound (d 2) v = d 5
  | "G" =>
    if (z 3).toNat ≠ 0 then
      let a := expCore (z 1).toNat (mkRat (z 2) (z 3).toNat) (z 4).toNat
      return a.value = z 5 ∧ a.scale = z 6 ∧ a.error = (z 7).toNat
    return false
  | "H" =>
    let some o := parseOut f | return false
    let KMax := (z 7).toNat; let Mag := (z 8).toNat
    let x : ℚ := mkRat (z 10) (z 11).toNat
    let W := startBits o
    let deep := (z 13).toNat
    let Ws := precisions W (max (deepScaled Mag 1443) (2 * (64 * (z 9).toNat)))
    let j := if x = 0 then some (roundedDiv o.mode o.q o.p) else o.firstSlot (steps (expCore KMax x) (noQuick o) Ws)
    return z 12 = W ∧ Ws = [W, 2 * W, 4 * W] ++ (if 4 * W < deep then [deep] else []) ∧ |x| ≤ 2 ^ Mag
      ∧ (o.last + 1) * o.p ≤ 2 ^ KMax * o.q -- exp_determinism's bound of the output
      ∧ j.map o.store = some (.slot (z 14))
  | "L" =>
    let N := (z 1).toNat
    let v := machine.logValue N (d 3)
    return 2 ≤ N ∧ N ≤ 9 ∧ logRel N ≤ 1001 / 1000 * d 2 ∧ v = d 4 ∧ machine.expBound (d 2) |v| = d 5
  | "U" =>
    if (z 3).toNat ≠ 0 then
      let a := logCore (z 1).toNat (mkRat (z 2) (z 3).toNat) (z 4).toNat
      return a.value = z 5 ∧ a.scale = z 6 ∧ a.error = (z 7).toNat
    return false
  | "lg_sum" =>
    let a := lgSumCore (mkRat (z 2) (z 3).toNat) (mkRat (z 4) (z 5).toNat) (z 1).toNat
    return a.value = z 6 ∧ a.scale = z 7 ∧ a.error = (z 8).toNat
  | "V" =>
    let some o := parseOut f | return false
    let bits := (z 7).toNat
    let x : ℚ := mkRat (z 8) (z 9).toNat
    let W := startBits o
    let deep := W + min bits 2048
    let j := if x = 1 then some 0 else o.firstSlot (steps (logCore bits x) (noQuick o) (precisions W bits))
    return z 10 = W ∧ z 11 = deep ∧ precisions W bits = [W, 2 * W, 4 * W] ++ (if 4 * W < deep then [deep] else [])
      ∧ 1 ≤ x * 2 ^ bits ∧ x ≤ 2 ^ bits ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p -- what log_determinism asks of bits and W
      ∧ j.map o.store = some (.slot (z 12))
  | "tan_double" =>
    let NS := (z 1).toNat; let NC := (z 2).toNat; let x := d 5
    let pole : Bool := machine.quarter x % 2 = 1 ∧ machine.sinPoly NS (machine.reduced x) = 0 -- tanPole
    let t := machine.tan NS NC x
    return tanSizes NS NC (d 3) (d 4) ∧ pole = (z 6 = 0 : Bool) ∧ (pole ∨ t = d 7 ∧ machine.tanBound (d 3) (d 4) t x = d 8)
  | "tan_core" =>
    let a := tanCore (z 1).toNat (z 2).toNat (mkRat (z 3) (z 4).toNat) (z 5).toNat
    return a.value = z 6 ∧ a.scale = z 7 ∧ a.error = (z 8).toNat
  | "tan_edge" =>
    let a := tanQuotient (z 1).toNat (z 2).toNat (z 3) (z 4) (z 5).toNat (z 6).toNat
    return a.value = z 7 ∧ a.scale = z 8 ∧ a.error = (z 9).toNat
  | "tan_path" =>
    let some o := parseOut f | return false
    let KMax := (z 8).toNat; let x := mkRat (z 9) (z 10).toNat
    let W := startBits o; let deep := W + 192
    let j := if x = 0 then some 0 else o.firstSlot (steps (tanCore (z 7).toNat KMax x) (noQuick o) (precisions W (3 * (64 * 1))))
    return z 11 = W ∧ z 12 = deep ∧ precisions W (3 * (64 * 1)) = [W, 2 * W, 4 * W] ++ (if 4 * W < deep then [deep] else [])
      ∧ tanEnds o KMax ∧ o.policy ≠ .wrap ∧ j.map o.store = some (.slot (z 13))
  | "tan_fp" =>
    let some o := parseOut f | return false
    let NS := (z 7).toNat; let NC := (z 8).toNat
    let (rd, x) := parseReading f 11
    let (X, exact) : ℚ × Bool := match rd with
      | .index _ p q j => (machine.inputDouble p q j, false)
      | _ => (x, true)
    let t := machine.tan NS NC X
    let B := machine.tanBound (d 9) (d 10) t X
    let bound := if exact then B else machine.rnd (B + machine.prod 12 (machine.rnd (1 / 2 ^ 50 * |X|)) (machine.tanSlope 47 t))
    let pole : Bool := machine.quarter X % 2 = 1 ∧ machine.sinPoly NS (machine.reduced X) = 0
    return tanSizes NS NC (d 9) (d 10) ∧ (exact ∨ o.p ≤ o.q) ∧ opt 16 = if pole then none else slot o (machine.fpDecide o t bound)
  | "tan_dd" =>
    let some o := parseOut f | return false
    let (rd, x) := parseReading f 14
    let X := machine.ddRead x rd
    let T (full : Bool) : ℚ := machine.ddTrigBound (if full then d 13 else d 11) (d 12) X.hi
    let v (full : Bool) : DD ℚ := machine.ddTan full X
    let far (full : Bool) : Bool := (machine.ddSinCos full true X).hi = 0 ∨ 1 / 2 ^ 32 < machine.ddTanReach (T full) (v full).hi
    let bound (full : Bool) : ℚ := machine.ddInputBound rd (machine.ddTanBound (T full) (v full).hi) X.hi (machine.tanSlope 50 (v full).hi)
    let one (full : Bool) : Option ℤ := if far full then none
      else match machine.ddAnswer o false (d 8) (d 9) (d 10) (v full) (bound full) with
        | some (.slot j) => some j
        | _ => none
    let j := (if z 7 = 1 then one false else none) <|> one true
    let W := (z 21).toNat
    let same (full : Bool) (i : ℕ) : Bool := if far full then 2 ^ 1023 ≤ d i else bound full = d i -- infinity reads as 2^1024
    return same false 19 ∧ same true 20 ∧ j = opt 23 ∧ ddConsts o (d 8) (d 9) (d 10) W ∧ tanEnds o (z 22).toNat
      ∧ 412 / 10 ^ 24 ≤ d 11 ∧ 183 / 2 ^ 106 ≤ d 13 ∧ 302 / 100 / 2 ^ 106 ≤ d 12 -- DdTrigSize
  | "terms" => -- the enum `series`: exp, sin, cos, atanh, sinh, cosh, log1p
    let S := (z 2).toNat
    let n := match z 1 with
      | 0 => expTerms S | 1 => seriesTerms (4 / 5) 3 S | 2 => seriesTerms (4 / 5) 2 S
      | 3 => atanTerms S | 4 => seriesTerms (9 / 25) 3 S | 5 => seriesTerms (9 / 25) 2 S | _ => logTerms S
    return n = (z 3).toNat
  | "pow_log" =>
    let l := machine.logHL (d 2)
    return z 1 = 11 ∧ l.hi = d 3 ∧ l.lo = d 4 -- NT, the terms of `logSplit`'s series
  | "pow_double" =>
    let fine := z 1 = 1; let N := (z 2).toNat; let M := (z 3).toNat; let x := d 6; let e := d 7
    let y := (machine.powExponent fine M x e).1; let v := machine.powValue fine N M x e
    return powSizes fine N M (d 4) (d 5) ∧ y = d 9 ∧ (|y| ≤ 745 : Bool) = (z 8 = 1 : Bool)
      ∧ (z 8 = 0 ∨ v = d 10 ∧ machine.powBound (d 4) (d 5) v y = d 11)
  | "pow_ln" =>
    let N := (z 1).toNat; let L := machine.lnBase (z 3).toNat; let x := d 6
    let y := (machine.pairExponent 58 L x).1; let v := machine.powBaseValue N L x
    return 4 ≤ N ∧ N ≤ 13 ∧ expRelLo N ≤ 1001 / 1000 * d 2 ∧ 2 ≤ z 3 ∧ z 3 < 2 ^ 64 ∧ L.hi = d 4 ∧ L.lo = d 5 ∧ y = d 7
      ∧ v = d 8 ∧ machine.powBound (d 2) (1 / 2 ^ 100) v y = d 9
  | "pow_core" =>
    let x := mkRat (z 4) (z 5).toNat; let e := mkRat (z 6) (z 7).toNat
    let a := powCore (z 1).toNat (z 2).toNat (z 3).toNat x e (z 8).toNat
    return a.value = z 9 ∧ a.scale = z 10 ∧ a.error = (z 11).toNat
  | "pow_exact" =>
    let r := exactPow (z 1).toNat (mkRat (z 2) (z 3).toNat) (mkRat (z 4) (z 5).toNat)
    return r = if f[6]! = "-" then none else some (mkRat (z 6) (z 7).toNat)
  | "pow_path" =>
    let some o := parseOut f | return false
    let Mag := (z 7).toNat; let KMax := (z 8).toNat; let bits := (z 9).toNat; let bitsE := (z 10).toNat
    let x := mkRat (z 14) (z 15).toNat; let e := mkRat (z 16) (z 17).toNat; let W := startBits o
    return z 12 = W ∧ z 13 = W + min (bitsE + bits) 2048 ∧ powGrids o KMax W bits x ∧ |e| ≤ 2 ^ Mag ∧ Mag ≤ 2048
      ∧ powSlot o Mag KMax bits (z 11).toNat W (bitsE + bits) x e = .slot (z 18)
  | "base_path" =>
    let some o := parseOut f | return false
    let Mag := (z 7).toNat; let KMax := (z 8).toNat; let bits := (z 9).toNat; let bitsE := (z 10).toNat
    let x := mkRat (z 15) (z 16).toNat; let W := startBits o
    return z 12 = W ∧ z 13 = W + min bitsE 2048 ∧ powGrids o KMax W bits (z 14) ∧ |x| ≤ 2 ^ Mag ∧ Mag ≤ 2048
      ∧ powSlot o Mag KMax bits (z 11).toNat W bitsE (z 14) x = .slot (z 17)
  | "pow_fp" =>
    let some o := parseOut f | return false
    let fine := z 7 = 1; let N := (z 8).toNat; let M := (z 9).toNat
    let (X, rb) := fpRead (parseReading f 12); let (E, re) := fpRead (parseReading f 17)
    let y := (machine.powExponent fine M X E).1; let v := machine.powValue fine N M X E
    let bound := machine.powInputs rb re (machine.powBound (d 10) (d 11) v y) v y E
    return powSizes fine N M (d 10) (d 11)
      ∧ opt 22 = if X ≤ 0 then none else if |y| ≤ 745 then slot o (machine.fpDecide o v bound) else none
  | "base_fp" =>
    let some o := parseOut f | return false
    let N := (z 7).toNat; let L := machine.lnBase (z 9).toNat
    let (X, re) := fpRead (parseReading f 10)
    let y := (machine.pairExponent 58 L X).1; let v := machine.powBaseValue N L X
    let bound := machine.powBaseInput re (machine.powBound (d 8) (1 / 2 ^ 100) v y) v y
    return 4 ≤ N ∧ N ≤ 13 ∧ expRelLo N ≤ 1001 / 1000 * d 8 ∧ opt 15 = slot o (machine.fpDecide o v bound)
  | "pow_dd" =>
    let some o := parseOut f | return false
    let (rdB, x) := parseReading f 19; let (rdE, e) := parseReading f 24
    let X := machine.ddRead x rdB; let E := machine.ddRead e rdE
    let one (full : Bool) : Option (DD ℚ × ℚ) :=
      let l := if full then machine.fullLog X else machine.leanLog X
      let y := machine.ddMul l E
      if 700 < |y.hi| then none
      else
        let v := machine.expOf (if full then machine.fullExpCore else machine.leanExpCore) expTables y
        let (R, Q, A, P) := if full then (d 13, d 14, d 17, d 18) else (d 12, 0, d 15, d 16)
        some (v, machine.ddPowBound (machine.ddExpRel R Q y.hi) (machine.ddLogBound A P l.hi) rdB.rel rdE.rel v.hi y.hi E.hi)
    let qu := z 32 = 1; let v := machine.quickPowWith (quickLogTable[·]!) (expTable₁[·]!) (expTable₂[·]!) x e
    let quick : Option ℤ :=
      if qu ∧ |machine.quickPowY e (machine.quickLogPartsWith (quickLogTable[·]!) x)| ≤ 700 then
        match machine.partsAnswer o false (machine.expPartsLimit (d 33) v.p) v with
        | some (.slot j) => some j
        | _ => none
      else none
    let exact : Option ℤ := if rdB.rel = 0 ∧ rdE.rel = 0 then exactSlot o (machine.doublePow x e) else none
    let (j, sizes) := powDd o f one quick exact qu
    let F : ℚ := o.q / o.p
    return sizes ∧ ((one false).map (·.2)).getD 0 = d 29 ∧ ((one true).map (·.2)).getD 0 = d 30 ∧ j = opt 31
      ∧ (qu → F ≤ 2 ^ 128 ∧ |e| ≤ 2 ^ 33 ∧ 107 / 100 * (104 / 10 ^ 21 + 101 / 10 ^ 22 * |e|) * F ≤ d 33)
  | "base_dd" =>
    let some o := parseOut f | return false
    let (rd, x) := parseReading f 20
    let y := machine.ddMul (machine.ddRead x rd) (machine.lnBase (z 19).toNat)
    let one (full : Bool) : Option (DD ℚ × ℚ) :=
      if 700 < |y.hi| then none
      else
        let v := machine.expOf (if full then machine.fullExpCore else machine.leanExpCore) expTables y
        some (v, machine.ddPowBaseBound (if full then machine.ddExpRel (d 13) (d 14) y.hi else machine.ddExpRel (d 12) 0 y.hi)
          (12 / 2 ^ 106 + rd.rel) v.hi y.hi)
    let (j, sizes) := powDd o f one
    return sizes ∧ ((one false).map (·.2)).getD 0 = d 25 ∧ ((one true).map (·.2)).getD 0 = d 26 ∧ j = opt 27
  | "root" => return rootDouble (d 1) = d 2
  | "hypot_double" => return machine.hypot (d 1) (d 2) = d 3
  | "iroot" => return iroot (z 1).toNat (z 2).toNat = (z 3).toNat
  | "root_core" =>
    let x := mkRat (z 2) (z 3).toNat; let W := (z 4).toNat
    let a := if z 1 = 2 then sqrtCore x W else cbrtCore x W
    return a.value = z 5 ∧ a.scale = z 6 ∧ a.error = (z 7).toNat
  | "root_exact" =>
    let x := mkRat (z 2) (z 3).toNat
    return (if z 1 = 2 then sqrtExact x else cbrtExact x) = if f[4]! = "-" then none else some (mkRat (z 4) (z 5).toNat)
  | "cbrt_double" =>
    let fine := z 1 = 1; let N := (z 2).toNat; let M := (z 3).toNat; let x := d 6
    return powSizes fine N M (d 4) (d 5) ∧ machine.cbrtValue fine N M x = d 7 ∧ machine.cbrtBound fine N M (d 4) (d 5) x = d 8
  | "root_kernel" =>
    let x : DD ℚ := ⟨d 2, d 3⟩
    let v := match z 1 with | 2 => machine.ddSqrt x | 3 => machine.leanCbrt x | _ => machine.fullCbrt x
    return v.hi = d 4 ∧ v.lo = d 5
  | "root_path" =>
    let some o := parseOut f | return false
    let near := (z 8).toNat; let W := startBits o
    let x := mkRat (z 11) (z 12).toNat; let y := mkRat (z 13) (z 14).toNat
    let (run, exact, extra) : (ℕ → Approx) × Option ℚ × ℕ := match z 7 with
      | 2 => (sqrtCore x, sqrtExact x, 3 * near / 2 - 24)
      | 3 => (cbrtCore x, cbrtExact x, 3 * near - 76)
      | _ => (sqrtCore (x ^ 2 + y ^ 2), sqrtExact (x ^ 2 + y ^ 2), 3 * near / 2 - 24)
    let slot := match exact with
      | some r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p))
      | none => o.escalate (steps run (noQuick o) (precisions W extra))
    return z 9 = W ∧ z 10 = W + min extra 2048 ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p ∧ slot = .slot (z 15)
  | "root_int" =>
    let some o := parseOut f | return false
    let near := (z 7).toNat; let dyadic := z 8 = 1
    let i := (z 9).toNat; let N := (z 10).toNat; let D := (z 11).toNat; let x := mkRat (z 12) (z 13).toNat
    let F : ℚ := o.q / o.p
    let pow (n : ℕ) : Bool := n = 2 ^ n.log2
    return opt 14 = slot o (some (machine.exactSqrtIndex o.mode dyadic i N D)) -- and what exactSqrt_determinism asks for:
      ∧ ((i * N : ℕ) : ℚ) / D = (if o.mode.isNearest then 4 else 1) * x * F ^ 2 ∧ i ≤ 2 ^ 53 ∧ 0 < D
      ∧ (if dyadic then pow N ∧ pow D ∧ D ≤ 2 ^ 1000 ∧ i * N ≤ 2 ^ 106 * D else D = 1 ∧ N < 2 ^ 53 ∧ i * N ≤ 2 ^ 104)
      ∧ (precisions (startBits o) (3 * near / 2 - 24)).any fun V => 8 * F * D * ((i * N / D).sqrt + 2 : ℕ) ≤ 2 ^ V
  | "root_fp" =>
    let some o := parseOut f | return false
    let (X, re) := fpRead (parseReading f 13)
    if z 7 = 2 then
      let v := machine.root X
      return 10000000001 / 10000000000 * u ≤ d 11 ∧ opt 18 = slot o (machine.fpDecide o v (machine.sqrtBound (d 11) re X v))
    let fine := z 8 = 1; let N := (z 9).toNat; let M := (z 10).toNat
    let v := machine.cbrtValue fine N M X; let B := machine.cbrtBound fine N M (d 11) (d 12) X
    let bound := if re = 0 then B
      else machine.rnd (B + machine.prod 12 (machine.rnd (1 / 2 ^ 50 * |X|)) |if X = 0 then 0 else machine.rnd (v / X)|)
    return powSizes fine N M (d 11) (d 12) ∧ opt 18 = slot o (machine.fpDecide o v bound)
  | "hypot_fp" =>
    let some o := parseOut f | return false
    let (X, rx) := fpRead (parseReading f 8); let (Y, ry) := fpRead (parseReading f 13)
    let v := machine.hypot X Y
    return 2 * u ≤ d 7 ∧ opt 18 = slot o (machine.fpDecide o v (machine.hypotBound (d 7) rx ry X Y v))
  | "root_dd" =>
    let some o := parseOut f | return false
    let (rd, x) := parseReading f 15
    let X := machine.ddRead x rd
    let v (full : Bool) : DD ℚ := if z 14 = 2 then machine.ddSqrt X else if full then machine.fullCbrt X else machine.leanCbrt X
    let bound (full : Bool) : ℚ := machine.ddInputBound rd (machine.ddRootBound (if full then d 13 else d 12) |(v full).hi|) X.hi
      |if X.hi = 0 then 0 else machine.rnd ((v full).hi / X.hi)|
    let one (full : Bool) : Option ℤ :=
      match machine.ddAnswer o false (d 9) (d 10) (d 11) (v full) (bound full) with
      | some (.slot j) => some j
      | _ => none
    return (if z 14 = 2 then 7 / 2 ^ 106 else 212 / 10 ^ 7 * u) ≤ d 12 ∧ 7 / 2 ^ 106 ≤ d 13
      ∧ ddConsts o (d 9) (d 10) (d 11) (z 8).toNat ∧ bound false = d 20 ∧ bound true = d 21
      ∧ ((if z 7 = 1 then one false else none) <|> one true) = opt 22
  | "hypot_dd" =>
    let some o := parseOut f | return false
    let (rx, x) := parseReading f 14; let (ry, y) := parseReading f 19
    let X := machine.ddRead x rx; let Y := machine.ddRead y ry
    let v := machine.ddHypot X Y
    let bound := machine.ddHypotBound (d 13) rx.rel ry.rel X.hi Y.hi v.hi
    let j := (match machine.ddAnswer o false (d 9) (d 10) (d 11) v bound with
      | some (.slot j) => some j
      | _ => none) <|> if toDouble x = x ∧ toDouble y = y then exactSlot o (machine.doubleHypot x y) else none
    return 13 / 2 ^ 106 ≤ d 13 ∧ ddConsts o (d 9) (d 10) (d 11) (z 8).toNat ∧ v.hi = d 24 ∧ v.lo = d 25 ∧ bound = d 26 ∧ j = opt 27
  | "ahyp_core" =>
    let x := mkRat (z 4) (z 5).toNat; let bits := (z 2).toNat; let mag := (z 3).toNat; let W := (z 6).toNat
    let a := match z 1 with | 0 => asinhCore bits mag x W | 1 => acoshCore bits mag x W | _ => atanhCore bits mag x W
    return a.value = z 7 ∧ a.scale = z 8 ∧ a.error = (z 9).toNat
  | "ahyp_exact" =>
    let x := mkRat (z 2) (z 3).toNat
    let e : Option ℚ := match z 1 with | 1 => (if x = 1 then some 0 else none) | _ => (if x = 0 then some 0 else none)
    return e = if f[4]! = "-" then none else some (mkRat (z 4) (z 5).toNat)
  | "ahyp_path" =>
    let some o := parseOut f | return false
    let bits := (z 8).toNat; let mag := (z 9).toNat; let deep := (z 10).toNat; let x := mkRat (z 13) (z 14).toNat
    let W := startBits o
    let (run, exact) : (ℕ → Approx) × Option ℚ := match z 7 with
      | 0 => (asinhCore bits mag x, if x = 0 then some 0 else none)
      | 1 => (acoshCore bits mag x, if x = 1 then some 0 else none)
      | _ => (atanhCore bits mag x, if x = 0 then some 0 else none)
    let slot := match exact with
      | some r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p))
      | none => o.escalate (steps run (noQuick o) (precisions W deep))
    -- and what the theorems ask of the bits
    return z 11 = W ∧ z 12 = W + min deep 2048 ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p ∧ slot = .slot (z 15)
      ∧ deep ≤ bits ∧ 0 < z 14 ∧ x.den ≤ 2 ^ deep ∧ |x| ≤ 2 ^ mag
  | "ahyp_fp" =>
    let some o := parseOut f | return false
    let sharp := z 8 = 1; let N := (z 9).toNat
    let (X, re) := fpRead (parseReading f 18)
    let input (B slope : ℚ) : ℚ := if re = 0 then B else machine.rnd (B + machine.prod 12 (machine.rnd (1 / 2 ^ 50 * |X|)) slope)
    let (pole, v, bound) : Bool × ℚ × ℚ := match z 7 with
      | 0 =>
        let m := machine.asinhMag sharp N |X|
        (false, Machine.signed X m, input (machine.asinhBound sharp (d 16) (d 11) (d 12) m) 1)
      | 1 =>
        let v := machine.acoshValue sharp N X
        (!(1 < X ∨ (X = 1 ∧ sharp ∧ re = 0)), v,
          input (machine.acoshFpBound sharp (d 17) (d 11) (d 13) (d 14) X v) (machine.acoshSlope X))
      | _ =>
        let m := machine.atanhValue N |X|
        (1 ≤ |X|, Machine.signed X m, input (machine.logAbsBound (d 10) (d 15) m) (machine.atanhSlope X))
    let sizes : Bool := 2 ≤ N ∧ N ≤ 9 ∧ logRel N ≤ 1001 / 1000 * d 10 ∧ logRel N + u ≤ 1001 / 1000 * d 11 ∧ d 11 ≤ 1 / 100
      ∧ d 10 ≤ 1 / 100 ∧ 5 / 2 * u ≤ d 12 ∧ 2 * u ≤ d 13 ∧ 2 * u ≤ d 14 ∧ 3 / 2 * u ≤ d 15
      ∧ 2 * hlRel + 541 / 100 * u ≤ 10001 / 10000 * d 16 ∧ 2 * hlRel + 602 / 100 * u ≤ 10001 / 10000 * d 17
      ∧ (z 7 ≠ 2 ∨ re = 0 ∨ o.p ≤ o.q)
    return sizes ∧ if pole then opt 25 = none else v = d 23 ∧ bound = d 24 ∧ opt 25 = slot o (machine.fpDecide o v bound)
  | "ahyp_double" =>
    let sharp := z 2 = 1; let N := (z 3).toNat; let x := d 12
    let (v, bound) : ℚ × ℚ := match z 1 with
      | 0 => let m := machine.asinhMag sharp N |x|; (Machine.signed x m, machine.asinhBound sharp (d 10) (d 5) (d 6) m)
      | 1 => let v := machine.acoshValue sharp N x; (v, machine.acoshFpBound sharp (d 11) (d 5) (d 7) (d 8) x v)
      | _ => let m := machine.atanhValue N |x|; (Machine.signed x m, machine.logAbsBound (d 4) (d 9) m)
    return 2 ≤ N ∧ N ≤ 9 ∧ v = d 13 ∧ bound = d 14
  | "ahyp_pole" => return z 4 = 0
  | "ahyp_dd" =>
    let some o := parseOut f | return false
    let (rd, x) := parseReading f 24
    let X := machine.ddRead x rd
    let A (full : Bool) := if full then d 17 else d 15
    let P (full : Bool) := if full then d 18 else d 16
    let (far, v, bound) : Bool × (Bool → DD ℚ) × (Bool → ℚ) := match z 14 with
      | 0 => (false, fun full => machine.ddAsinh full X,
          fun full => machine.ddInputBound rd (machine.ddLogPlus (A full) (P full) (d 19) (machine.ddAsinh full X).hi) X.hi 1)
      | 1 => (!(1 < X.hi ∨ (X.hi = 1 ∧ rd.rel = 0)), fun full => machine.ddAcosh full X,
          fun full => machine.ddInputBound rd (machine.ddLogPlus (A full) (P full) (d 20) (machine.ddAcosh full X).hi) X.hi
            (machine.acoshSlope X.hi))
      | _ => (1 ≤ |X.hi|, fun full => machine.ddAtanh full X,
          fun full => machine.ddInputBound rd (machine.ddAtanhBound (A full) (P full) (d 21) (d 22) (d 23) (machine.ddAtanh full X).hi)
            X.hi (machine.atanhSlope X.hi))
    let one (full : Bool) : Option ℤ := if far then none
      else match machine.ddAnswer o false (d 9) (d 10) (d 11) (v full) (bound full) with
        | some (.slot j) => some j
        | _ => none
    let same (full : Bool) (i : ℕ) : Bool := if far then 2 ^ 1023 ≤ |d i| else bound full = d i
    let sizes : Bool := 126 / 10 ^ 9 * u ≤ d 15 ∧ 21 / 2 ^ 106 ≤ d 16 ∧ 83 / 10 / 2 ^ 106 ≤ d 17 ∧ 113 / 10 / 2 ^ 106 ≤ d 18
      ∧ d 16 ≤ 1 ∧ d 18 ≤ 1 ∧ 17 / 2 ^ 106 ≤ d 19 ∧ 23 / 2 ^ 106 ≤ d 20 ∧ 8 / 2 ^ 106 ≤ d 21 ∧ 12 / 2 ^ 106 ≤ d 22 ∧ 1 ≤ d 23
    return sizes ∧ ddConsts o (d 9) (d 10) (d 11) (z 8).toNat ∧ same false 29 ∧ same true 30
      ∧ ((if z 7 = 1 then one false else none) <|> one true) = opt 31
  | "atan_eighths" => return atanEighths (z 1).toNat (z 2).toNat = z 3
  | "atan_core" =>
    let a := atanCore (z 1) (z 2) (z 3).toNat
    return a.value = z 4 ∧ a.scale = z 5 ∧ a.error = (z 6).toNat
  | "atan2_core" =>
    let a := atan2Core (z 1) (z 2) (z 3) (z 4) (z 5).toNat
    return a.value = z 6 ∧ a.scale = z 7 ∧ a.error = (z 8).toNat
  | "atan_size" => -- what `AtanSize` asks of the code's constants
    let N := (z 2).toNat
    return 2 ≤ N ∧ N ≤ 11 ∧ atanRel N ≤ 1001 / 1000 * d 3 ∧ atanAbs N ≤ 1001 / 1000 * d 4
      ∧ atanRel N + u ≤ 1001 / 1000 * d 5 ∧ atanAbs N + 161 / 100 * u ≤ 1001 / 1000 * d 6 ∧ d 3 ≤ 1 / 100 ∧ d 5 ≤ 1 / 100
  | "atan_double" => return machine.atanValue (z 2).toNat (d 3) = d 4
  | "atan2_double" => return machine.atan2Value (z 2).toNat (d 3) (d 4) = d 5
  | "atan_path" =>
    let some o := parseOut f | return false
    let bits := (z 8).toNat; let W := startBits o
    let (run, exact) : (ℕ → Approx) × Option ℚ := match z 7 with
      | 0 => (atanCore (z 11) (z 12), if z 11 = 0 then some 0 else none)
      | _ => (atan2Core (z 11) (z 12) (z 13) (z 14), if z 11 = 0 ∧ 0 ≤ z 13 then some 0 else none)
    let slot := match exact with
      | some r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p))
      | none => o.escalate (steps run (noQuick o) (precisions W bits))
    -- what `atan_determinism` and `atan2_determinism` ask of the bits and the start
    let by' := (z 16).toNat; let bx := (z 17).toNat
    let held : Bool := if z 7 = 0 then 0 < z 12 ∧ (mkRat (z 11) (z 12).toNat).den ≤ 2 ^ bits
      else 0 < z 12 ∧ 0 < z 14 ∧ by' + bx = bits ∧ (mkRat (z 11) (z 12).toNat).den ≤ 2 ^ by'
        ∧ |mkRat (z 13) (z 14).toNat| ≤ 2 ^ bx
    return held ∧ bits ≤ 2048 ∧ 16 ≤ W ∧ W ≤ 1024 ∧ z 9 = W ∧ z 10 = W + min bits 2048 ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p
      ∧ slot = .slot (z 15)
  | "atan_fp" =>
    let some o := parseOut f | return false
    let inRange := z 8 = 1; let N := (z 9).toNat
    let (Y, ry) := fpRead (parseReading f 14); let (X, rx) := fpRead (parseReading f 19)
    let x := (parseReading f 19).2
    let (v, bound) : ℚ × ℚ := if z 7 = 0 then
        let v := machine.atanValue N X
        let B := machine.logAbsBound (d 10) (d 11) |v|
        (v, if rx = 0 then B else machine.rnd (B + machine.prod 12 (machine.rnd (1 / 2 ^ 50 * |X|)) 1))
      else
        let v := machine.atan2Value N Y X
        (v, machine.rnd (machine.logAbsBound (d 12) (d 13) |v| + (ry + rx)))
    let sizes : Bool := 2 ≤ N ∧ N ≤ 11 ∧ atanRel N ≤ 1001 / 1000 * d 10 ∧ atanAbs N ≤ 1001 / 1000 * d 11
      ∧ atanRel N + u ≤ 1001 / 1000 * d 12 ∧ atanAbs N + 161 / 100 * u ≤ 1001 / 1000 * d 13 ∧ d 10 ≤ 1 / 100 ∧ d 12 ≤ 1 / 100
    let most : ℤ := if z 7 = 0 then 2 else 4
    let held : Bool := (!inRange ∨ (o.first * o.p ≤ -most * o.q ∧ most * o.q ≤ o.last * o.p))
      ∧ (z 7 = 0 ∨ x = 0 ∨ 1 / 2 ^ 64 ≤ |x|)
    let j := match (machine.fpDecide o v bound).bind (o.finish inRange) with
      | some (.slot j) => some j
      | _ => none
    return sizes ∧ held ∧ v = d 24 ∧ bound = d 25 ∧ j = opt 26
  | "atan_dd_try" =>
    let some o := parseOut f | return false
    let inRange := z 15 = 1
    let (ry, y) := parseReading f 16; let (rx, x) := parseReading f 21
    let Y := machine.ddRead y ry; let X := machine.ddRead x rx
    let A (full : Bool) : ℚ := if full then d 13 else d 12
    let (v, bound) : (Bool → DD ℚ) × (Bool → ℚ) := if z 14 = 0 then
        (fun full => machine.ddAtan full X, fun full => machine.ddInputBound rx (A full) X.hi 1)
      else (fun full => machine.ddAtan2 full Y X, fun full => machine.rnd (A full + (ry.rel + rx.rel)))
    let one (full : Bool) : Option ℤ :=
      match machine.ddAnswer o inRange (d 9) (d 10) (d 11) (v full) (bound full) with
      | some (.slot j) => some j
      | _ => none
    let most : ℚ := if z 14 = 0 then 2 else 4
    let held : Bool := !inRange ∨ (o.first * o.p ≤ -most * o.q ∧ most * o.q ≤ o.last * o.p)
    let range (w : ℚ) : Bool := (w = 0 ∨ 1 / 2 ^ 256 ≤ |w|) ∧ |w| ≤ 2 ^ 380
    return 1736 / 1000 / 10 ^ 22 ≤ d 12 ∧ 278 / 10 / 2 ^ 106 ≤ d 13 ∧ held ∧ range x ∧ range y
      ∧ ddConsts o (d 9) (d 10) (d 11) (z 8).toNat ∧ bound false = d 26 ∧ bound true = d 27
      ∧ ((if z 7 = 1 then one false else none) <|> one true) = opt 28
  | "asin_core" =>
    let a := arcsinCore (z 1 = 1) (mkRat (z 2) (z 3).toNat) (z 4).toNat
    return a.value = z 5 ∧ a.scale = z 6 ∧ a.error = (z 7).toNat
  | "asin_size" => return asinSizes (z 2).toNat (d 3) (d 4)
  | "asin_double" =>
    let N := (z 2).toNat; let x := d 5
    return asinSizes N (d 3) (d 4) ∧ machine.asinValue N x = d 6 ∧ machine.relBound 92 (d 3) (machine.asinAbs N |x|) = d 7
      ∧ machine.acosValue N x = d 8 ∧ machine.relBound 93 (d 4) (machine.acosValue N x) = d 9
  | "asin_fp" =>
    let some o := parseOut f | return false
    let inRange := z 8 = 1; let N := (z 9).toNat
    let (X, rx) := fpRead (parseReading f 12)
    let x := (parseReading f 12).2
    -- where the reading leaves (−1, 1) inexactly the code's slope is infinite or no number, and nothing decides
    let pole : Bool := !(|X| < 1 ∨ (|X| = 1 ∧ rx = 0))
    let (v, B) : ℚ × ℚ := if z 7 = 0 then (machine.asinValue N X, machine.relBound 92 (d 10) (machine.asinAbs N |X|))
      else (machine.acosValue N X, machine.relBound 93 (d 11) (machine.acosValue N X))
    let bound := if rx = 0 then B else machine.rnd (B + machine.prod 12 (machine.rnd (1 / 2 ^ 50 * |X|)) (machine.asinSlope X))
    let most : ℤ := if z 7 = 0 then 2 else 4
    let held : Bool := (!inRange ∨ (o.first * o.p ≤ -most * o.q ∧ most * o.q ≤ o.last * o.p)) ∧ |x| ≤ 1
    let j := match (machine.fpDecide o v bound).bind (o.finish inRange) with
      | some (.slot j) => some j
      | _ => none
    return asinSizes N (d 10) (d 11) ∧ held ∧ (if pole then opt 19 = none else v = d 17 ∧ bound = d 18 ∧ j = opt 19)
  | "asin_path" =>
    let some o := parseOut f | return false
    let acos := z 7 = 1
    let bits := (z 8).toNat; let W := startBits o
    let x := mkRat (z 11) (z 12).toNat
    let exact : Option ℚ := if (if acos then x = 1 else x = 0) then some 0 else none
    let slot := match exact with
      | some r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p))
      | none => o.escalate (steps (arcsinCore acos x) (noQuick o) (precisions W bits))
    -- what `arc_determinism` asks of the input, the bits and the start
    let held : Bool := 0 < z 12 ∧ |x| ≤ 1 ∧ x.den ≤ 2 ^ bits
    return held ∧ bits ≤ 2048 ∧ 16 ≤ W ∧ W ≤ 1024 ∧ z 9 = W ∧ z 10 = W + min bits 2048 ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p
      ∧ slot = .slot (z 13)
  | "asin_dd_try" =>
    let some o := parseOut f | return false
    let inRange := z 15 = 1; let acos := z 14 = 1
    let (rx, x) := parseReading f 16
    let X := machine.ddRead x rx
    let A (full : Bool) : ℚ := if full then d 13 else d 12
    let bound (full : Bool) : ℚ := machine.ddInputBound rx (A full) X.hi (machine.asinSlope X.hi)
    -- where the reading's high part leaves (−1, 1), or reaches ±1 inexactly, the code's slope is infinite or no number
    let far : Bool := !(|X.hi| < 1 ∨ (|X.hi| = 1 ∧ rx.rel = 0))
    let one (full : Bool) : Option ℤ :=
      match machine.ddAnswer o inRange (d 9) (d 10) (d 11) (machine.ddArc full acos X) (bound full) with
      | some (.slot j) => some j
      | _ => none
    let most : ℚ := if acos then 4 else 2
    let held : Bool := (!inRange ∨ (o.first * o.p ≤ -most * o.q ∧ most * o.q ≤ o.last * o.p)) ∧ |x| ≤ 1
      ∧ (x = 0 ∨ 1 / 2 ^ 256 ≤ |x|)
    return 535 / 100 / 10 ^ 22 ≤ d 12 ∧ 36 / 2 ^ 106 ≤ d 13 ∧ held ∧ ddConsts o (d 9) (d 10) (d 11) (z 8).toNat
      ∧ (if far then opt 23 = none
         else bound false = d 21 ∧ bound true = d 22 ∧ ((if z 7 = 1 then one false else none) <|> one true) = opt 23)
  | "coef" => -- the double-double series' coefficients: a last bit rarely shows in a result
    let k := (z 2).toNat
    let c : Option ℚ := match f[1]! with
      | "lean_asin" => some (machine.leanAsinCoef k) | "lean_atan" => some (machine.leanAtanCoef (k + 1))
      | "full_atan" => some (machine.fullAtanCoef (k + 4)) | _ => none
    return c = some (d 3)
  | "pi_trig_core" =>
    let a := piTrigCore (z 1 = 1) (z 2) (z 3).toNat (z 4).toNat
    let e : Option ℚ := if f[8]! = "-" then none else some (mkRat (z 8) (z 9).toNat)
    return a.value = z 5 ∧ a.scale = z 6 ∧ a.error = (z 7).toNat ∧ piTrigExact (z 1 = 1) (z 2) (z 3).toNat = e
  | "pi_tan_core" =>
    let a := piTanCore (z 1).toNat (z 2) (z 3).toNat (z 4).toNat
    let e : Option ℚ := if f[8]! = "-" then none else some (mkRat (z 8) (z 9).toNat)
    return a.value = z 5 ∧ a.scale = z 6 ∧ a.error = (z 7).toNat ∧ piTanExact (z 2) (z 3).toNat = e
  | "pi_scale_core" =>
    let a := piScaleCore (z 1 = 1) (z 2).toNat (z 3) (z 4).toNat (z 5).toNat
    return a.value = z 6 ∧ a.scale = z 7 ∧ a.error = (z 8).toNat
  | "pi_trig_path" =>
    let some o := parseOut f | return false
    let cosine := z 7 = 1; let near := (z 8).toNat; let W := startBits o
    let num := z 11; let den := (z 12).toNat
    let slot := match piTrigExact cosine num den with
      | some r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p))
      | none => o.escalate (steps (piTrigCore cosine num den) (noQuick o) (precisions W (2 * near - 16)))
    -- what `piTrig_determinism` asks of the input, the bits and the start
    let held : Bool := 0 < den ∧ den ≤ 2 ^ near ∧ near ≤ 1032
    return held ∧ 16 ≤ W ∧ W ≤ 1024 ∧ z 9 = W ∧ z 10 = W + min (2 * near - 16) 2048 ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p
      ∧ slot = .slot (z 13)
  | "pi_cast_path" =>
    let some o := parseOut f | return false
    let up := z 7 = 1; let Bits := (z 8).toNat; let near := (z 9).toNat; let W := startBits o
    let num := z 12; let den := (z 13).toNat
    let slot := if num = 0 then o.store (roundedDiv o.mode 0 o.p)
      else o.escalate (steps (piScaleCore up Bits num den) (noQuick o) (precisions W near))
    -- what `piCast_determinism` asks
    let held : Bool := 0 < den ∧ den ≤ 2 ^ near ∧ near ≤ 2048 ∧ |mkRat num den| ≤ 2 ^ Bits
    return held ∧ 16 ≤ W ∧ W ≤ 1024 ∧ z 10 = W ∧ z 11 = W + min near 2048 ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p
      ∧ slot = .slot (z 14)
  | "pi_tan_path" =>
    let some o := parseOut f | return false
    let KMax := (z 7).toNat; let near := (z 8).toNat; let W := startBits o
    let num := z 11; let den := (z 12).toNat
    let slot := match piTanExact num den with
      | some r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p))
      | none => o.escalate (steps (piTanCore KMax num den) (noQuick o) (precisions W near))
    -- what `piTan_determinism` asks of the input: its bits, and 2^-KMax to the nearest pole ⌊t⌋ + ½
    let t := mkRat num den
    let held : Bool := 0 < den ∧ den ≤ 2 ^ near ∧ near ≤ 2048 ∧ 1 / 2 ^ KMax ≤ |t - ((t.floor : ℚ) + 1 / 2)|
    return held ∧ 16 ≤ W ∧ W ≤ 1024 ∧ z 9 = W ∧ z 10 = W + min near 2048 ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p
      ∧ slot = .slot (z 13)
  | "pi_trig_fp" =>
    let some o := parseOut f | return false
    let cosine := z 7 = 1; let NS := (z 8).toNat; let NC := (z 9).toNat
    let ja := z 11; let B := (z 12).toNat
    let v := machine.piTrigDouble NS NC cosine (piQuarter ja B).1 (piQuarter ja B).2 (B : ℚ)
    let bound := machine.piTrigBound (d 10) v (machine.piTrigR (piQuarter ja B).2 (B : ℚ))
    let j := match (machine.fpDecide o v bound).bind (o.finish false) with
      | some (.slot j) => some j
      | _ => none
    return 3 ≤ NS ∧ NS ≤ 9 ∧ 3 ≤ NC ∧ NC ≤ 10 ∧ trigRel NS NC ≤ 1001 / 1000 * d 10 -- what `TrigSize` asks
      ∧ 0 < B ∧ B < 2 ^ 52 ∧ |ja| < 2 ^ 52 ∧ v = d 13 ∧ bound = d 14 ∧ j = opt 15
  | "pi_trig_dd" =>
    let some o := parseOut f | return false
    let cosine := z 7 = 1; let inRange := z 9 = 1
    let ja := z 16; let B := (z 17).toNat
    let k := (piQuarter ja B).1; let rem := (piQuarter ja B).2
    let v (full : Bool) : DD ℚ := machine.piTrigPair full cosine k rem (B : ℚ)
    let bound (full : Bool) : ℚ := machine.piTrigPairBound (if full then d 14 else d 13) (d 15) rem (B : ℚ)
    let slot (full : Bool) : Option ℤ := match machine.ddAnswer o inRange (d 10) (d 11) (d 12) (v full) (bound full) with
      | some (.slot j) => some j
      | _ => none
    return (v false).hi = d 18 ∧ (v false).lo = d 19 ∧ bound false = d 20
      ∧ (v true).hi = d 21 ∧ (v true).lo = d 22 ∧ bound true = d 23
      ∧ ((if z 8 = 1 then slot false else none) <|> slot true) = opt 25
      -- what `piTrig_determinism` asks of the reduction, the sizes and the output
      ∧ 0 < B ∧ B < 2 ^ 52 ∧ |ja| < 2 ^ 52 ∧ ddConsts o (d 10) (d 11) (d 12) (z 24).toNat
      ∧ 412 / 10 ^ 24 ≤ d 13 ∧ 183 / 2 ^ 106 ≤ d 14 ∧ 302 / 100 / 2 ^ 106 ≤ d 15
      ∧ (inRange → o.first * o.p ≤ -o.q ∧ (o.q : ℤ) ≤ o.last * o.p)
  | "pi_tan_fp" =>
    let some o := parseOut f | return false
    let NS := (z 7).toNat; let NC := (z 8).toNat
    let ja := z 11; let B := (z 12).toNat
    let k := (piQuarter ja B).1; let rem := (piQuarter ja B).2
    let pole : Bool := k % 2 = 1 ∧ machine.sinPoly NS (machine.piTrigR rem (B : ℚ)) = 0 -- piTanPole
    let v := machine.piTanDouble NS NC k rem (B : ℚ)
    let bound := machine.piTanBound (d 9) v
    let j := match (machine.fpDecide o v bound).bind (o.finish false) with
      | some (.slot j) => some j
      | _ => none
    return tanSizes NS NC (d 9) (d 10) ∧ 0 < B ∧ B < 2 ^ 52 ∧ |ja| < 2 ^ 52
      ∧ (if pole then opt 15 = none else v = d 13 ∧ bound = d 14 ∧ j = opt 15)
  | "pi_tan_dd" =>
    let some o := parseOut f | return false
    let ja := z 15; let B := (z 16).toNat; let near := z 17
    let k := (piQuarter ja B).1; let rem := (piQuarter ja B).2
    let Abs (full : Bool) : ℚ := if full then d 13 else d 12
    let v (full : Bool) : DD ℚ := machine.piTanPair full k rem (B : ℚ)
    let bound (full : Bool) : ℚ := machine.piTanPairBound (Abs full) (d 14) rem (B : ℚ) (v full).hi
    let r := machine.piTrigPairR rem (B : ℚ)
    let far (full : Bool) : Bool := (machine.ddSinCos full (k % 2 ≠ 1) r).hi = 0 -- piTanPairFar
      ∨ 1 / 2 ^ 32 < machine.ddTanReach (machine.ddTrigBound (Abs full) (d 14) r.hi) (v full).hi
    let slot (full : Bool) : Option ℤ :=
      if far full then none else match machine.ddAnswer o false (d 9) (d 10) (d 11) (v full) (bound full) with
        | some (.slot j) => some j
        | _ => none
    let same (full : Bool) (i : ℕ) : Bool := if far full then f[i]! = "-" else (v full).hi = d i ∧ (v full).lo = d (i + 1)
      ∧ bound full = d (i + 2)
    return same false 18 ∧ same true 21 ∧ ((if z 7 = 1 then slot false else none) <|> slot true) = opt 24
      ∧ 0 < B ∧ B < 2 ^ 52 ∧ |ja| < 2 ^ 52 ∧ 128 ≤ near ∧ near ≤ 2048 ∧ ddConsts o (d 9) (d 10) (d 11) (z 8).toNat
      ∧ 412 / 10 ^ 24 ≤ d 12 ∧ 183 / 2 ^ 106 ≤ d 13 ∧ 302 / 100 / 2 ^ 106 ≤ d 14
  | "pi_cast_dd" =>
    let some o := parseOut f | return false
    let up := z 14 = 1; let ja := z 15; let B := (z 16).toNat
    let v := machine.piCastPair up (ja : ℚ) (B : ℚ)
    let bound := machine.piCastPairBound v.hi
    let j := match machine.ddAnswer o false (d 9) (d 10) (d 11) v bound with
      | some (.slot j) => some j
      | _ => none
    return 0 < B ∧ B < 2 ^ 52 ∧ |ja| < 2 ^ 53 ∧ ddConsts o (d 9) (d 10) (d 11) (z 8).toNat
      ∧ v.hi = d 17 ∧ v.lo = d 18 ∧ bound = d 19 ∧ j = opt 20
  | "pi_arc_dd" =>
    let some o := parseOut f | return false
    let fn := z 14; let N := (z 15).toNat; let D := (z 16).toNat
    let (ry, y) := parseReading f 17; let (rx, x) := parseReading f 22
    let Y := machine.ddRead y ry; let X := machine.ddRead x rx
    let A (full : Bool) : ℚ := if full then d 13 else d 12
    let far : Bool := fn ≤ 1 ∧ !(|X.hi| < 1 ∨ (|X.hi| = 1 ∧ rx.rel = 0)) -- ddAsinFar
    let kernel (full : Bool) : DD ℚ × ℚ :=
      if fn ≤ 1 then (machine.ddArc full (fn = 1) X, machine.ddInputBound rx (A full) X.hi (machine.asinSlope X.hi))
      else if fn = 2 then (machine.ddAtan full X, machine.ddInputBound rx (A full) X.hi 1)
      else (machine.ddAtan2 full Y X, machine.rnd (A full + (ry.rel + rx.rel)))
    let c := machine.ddOverPi (D : ℚ) (N : ℚ)
    let v (full : Bool) : DD ℚ := machine.ddMul (kernel full).1 c
    let bound (full : Bool) : ℚ := machine.ddScaledBound (kernel full).2 c.hi (v full).hi
    let slot (full : Bool) : Option ℤ := match machine.ddAnswer o false (d 9) (d 10) (d 11) (v full) (bound full) with
      | some (.slot j) => some j
      | _ => none
    let same (full : Bool) (i : ℕ) : Bool := (v full).hi = d i ∧ (v full).lo = d (i + 1) ∧ bound full = d (i + 2)
    let range (w : ℚ) : Bool := (w = 0 ∨ 1 / 2 ^ 256 ≤ |w|) ∧ |w| ≤ 2 ^ 380
    let sizes : Bool := if fn ≤ 1 then 535 / 100 / 10 ^ 22 ≤ d 12 ∧ 36 / 2 ^ 106 ≤ d 13
      else 1736 / 1000 / 10 ^ 22 ≤ d 12 ∧ 278 / 10 / 2 ^ 106 ≤ d 13
    return 0 < N ∧ N < 2 ^ 53 ∧ 0 < D ∧ D < 2 ^ 53 ∧ sizes ∧ range x ∧ range y ∧ (fn ≤ 1 → |x| ≤ 1)
      ∧ ddConsts o (d 9) (d 10) (d 11) (z 8).toNat
      ∧ (if far then opt 33 = none
         else same false 27 ∧ same true 30 ∧ ((if z 7 = 1 then slot false else none) <|> slot true) = opt 33)
  | "pi_arc_core" =>
    let fn := z 1; let yn := z 2; let yd := z 3; let xn := z 4; let xd := z 5
    let N := (z 6).toNat; let D := (z 7).toNat; let Amp := (z 8).toNat; let Down := (z 9).toNat
    let a := piArcCore (arcRunOf fn yn yd xn xd) Amp Down N D (z 10).toNat
    let e : Option ℚ := if f[11]! = "-" then none else some (mkRat (z 11) (z 12).toNat)
    let half := arcHalfOf fn (mkRat yn yd.toNat) (mkRat xn xd.toNat)
    return arcUnitOk Amp Down N D ∧ half.map (fun h => h * (D : ℚ) / (N : ℚ)) = e
      ∧ (e.isSome ∨ a.value = z 13 ∧ a.scale = z 14 ∧ a.error = (z 15).toNat)
  | "pi_arc_path" =>
    let some o := parseOut f | return false
    let fn := z 7; let Amp := (z 8).toNat; let Down := (z 9).toNat; let N := (z 10).toNat; let D := (z 11).toNat
    let bits := (z 12).toNat; let W := startBits o
    let yn := z 15; let yd := z 16; let xn := z 17; let xd := z 18
    let by' := (z 19).toNat; let bx := (z 20).toNat
    let y := mkRat yn yd.toNat; let x := mkRat xn xd.toNat
    let slot := match (arcHalfOf fn y x).map (fun h => h * (D : ℚ) / (N : ℚ)) with
      | some r => o.store (roundedDiv o.mode (r.num * o.q) (r.den * o.p))
      | none => o.escalate (steps (piArcCore (arcRunOf fn yn yd xn xd) Amp Down N D) (noQuick o) (precisions W bits))
    -- what the theorems ask: the unit's constants, the precisions' cap, the inputs' bits
    let held : Bool := arcUnitOk Amp Down N D ∧ bits ≤ 2048 ∧ 4 * W + Amp + Down + 4 ≤ 4096
      ∧ W + bits + Amp + Down + 4 ≤ 4096 ∧ 0 < yd ∧ 0 < xd
      ∧ (if fn = 3 then y.den ≤ 2 ^ by' ∧ |x| ≤ 2 ^ bx ∧ by' + bx = bits else x.den ≤ 2 ^ bits ∧ (fn = 2 ∨ |x| ≤ 1))
    return held ∧ 16 ≤ W ∧ z 13 = W ∧ z 14 = W + min bits 2048 ∧ o.q * 2 ^ 9 ≤ 2 ^ W * o.p ∧ slot = .slot (z 21)
  | "pi_arc_fp" =>
    let some o := parseOut f | return false
    let fn := z 7; let K := (z 8).toNat; let N := (z 13).toNat; let D := (z 14).toNat
    let (Y, ry) := fpRead (parseReading f 15); let (X, rx) := fpRead (parseReading f 20)
    let x := (parseReading f 20).2
    let pole : Bool := fn ≤ 1 ∧ !(|X| < 1 ∨ (|X| = 1 ∧ rx = 0)) -- asinPole
    let (v, bound₀) : ℚ × ℚ :=
      if fn = 0 then (machine.asinValue K X, machine.relBound 92 (d 9) (machine.asinAbs K |X|))
      else if fn = 1 then (machine.acosValue K X, machine.relBound 93 (d 10) (machine.acosValue K X))
      else if fn = 2 then (machine.atanValue K X, machine.logAbsBound (d 9) (d 10) |machine.atanValue K X|)
      else (machine.atan2Value K Y X, machine.rnd (machine.logAbsBound (d 11) (d 12) |machine.atan2Value K Y X| + (ry + rx)))
    let bound := if fn = 3 ∨ rx = 0 then bound₀
      else machine.rnd (bound₀ + machine.prod 12 (machine.rnd (1 / 2 ^ 50 * |X|)) (if fn = 2 then 1 else machine.asinSlope X))
    let c := machine.piArcConst (N : ℚ) (D : ℚ)
    let yv := machine.piArcDouble v c
    let j := match (machine.fpDecide o yv (machine.piArcBound bound c yv)).bind (o.finish false) with
      | some (.slot j) => some j
      | _ => none
    let sizes : Bool := if fn ≤ 1 then asinSizes K (d 9) (d 10) else atanSizes K (d 9) (d 10) (d 11) (d 12)
    -- the theorems' inputs: in [-1, 1] for asin and acos, an x of atan2 that is 0 or past 2^-64; n and d below 2^53
    let held : Bool := 0 < N ∧ N < 2 ^ 53 ∧ 0 < D ∧ D < 2 ^ 53
      ∧ (if fn = 3 then x = 0 ∨ 1 / 2 ^ 64 ≤ |x| else fn = 2 ∨ |x| ≤ 1)
    return sizes ∧ held ∧ (if pole then opt 27 = none else v = d 25 ∧ bound = d 26 ∧ j = opt 27)
  | "pi_cast_fp" =>
    let some o := parseOut f | return false
    let up := z 7 = 1; let ja := z 8; let B := (z 9).toNat
    let v := machine.piCastDouble up (ja : ℚ) (B : ℚ)
    let bound := machine.piCastBound v
    let j := match (machine.fpDecide o v bound).bind (o.finish false) with
      | some (.slot j) => some j
      | _ => none
    return 0 < B ∧ B < 2 ^ 52 ∧ |ja| < 2 ^ 53 ∧ v = d 10 ∧ bound = d 11 ∧ j = opt 12
  | "asin_step" => return asinStep.getD (z 1).toNat 0 = (z 2).toNat ∧ asinStep.length = 92
  | "asin_dd" =>
    let v := machine.ddArc (z 2 = 1) (z 1 = 1) ⟨d 3, d 4⟩
    return v.hi = d 5 ∧ v.lo = d 6
  | "atan_dd" =>
    let v := machine.ddAtan (z 1 = 1) ⟨d 2, d 3⟩
    return v.hi = d 4 ∧ v.lo = d 5
  | "atan2_dd" =>
    let v := machine.ddAtan2 (z 1 = 1) ⟨d 2, d 3⟩ ⟨d 4, d 5⟩
    return v.hi = d 6 ∧ v.lo = d 7
  | _ => return false

def main (args : List String) : IO UInt32 := do
  let lines ← IO.FS.lines args.head!
  let mut bad := 0
  for l in lines do
    unless check (l.splitOn " ").toArray do
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"differs from the C++: {l}"
  IO.println s!"{lines.size} results of the C++ computed again by the Lean definitions, {bad} differ"
  return if bad = 0 ∧ 0 < lines.size then 0 else 1
