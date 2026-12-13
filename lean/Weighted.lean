import Std

/-! Executable core for the weighted finite maxima. All arithmetic
uses unbounded naturals. Compiling this module makes the full finite
evaluation practical. Its upper-bound proofs live in Audit. -/
namespace Weighted

structure Vec where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  deriving Repr, DecidableEq, BEq

@[inline] def vector (f : Nat → Nat) : Vec := ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7⟩
def lane (v : Vec) : Nat → Nat
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | 7 => v.v7
  | _ => 0

@[inline] def dot (a b : Vec) : Nat :=
  a.v0*b.v0 + a.v1*b.v1 + a.v2*b.v2 + a.v3*b.v3 + a.v4*b.v4 + a.v5*b.v5 + a.v6*b.v6 + a.v7*b.v7

@[inline] def joint (w : Vec) (f : Array Nat) (a b : Vec) : Nat :=
   w.v0 * f.getD (a.v0+b.v0) 0 +
   w.v1 * f.getD (a.v1+b.v1) 0 +
   w.v2 * f.getD (a.v2+b.v2) 0 +
   w.v3 * f.getD (a.v3+b.v3) 0 +
   w.v4 * f.getD (a.v4+b.v4) 0 +
   w.v5 * f.getD (a.v5+b.v5) 0 +
   w.v6 * f.getD (a.v6+b.v6) 0 +
   w.v7 * f.getD (a.v7+b.v7) 0

structure Coeff where
  x : Vec
  y : Vec
  z : Vec
  w : Vec

structure Entry where
  index : Vec
  f1 : Vec
  f2 : Vec
  f4 : Vec

def entry (f : Array Nat) (a : Vec) : Entry :=
  ⟨a, vector (fun i => f.getD (lane a i) 0),
      vector (fun i => f.getD (2*lane a i) 0),
      vector (fun i => f.getD (4*lane a i) 0)⟩

structure Curve where
  f : Array Nat
  data : List Entry

def prepare (q : List Vec) (f : Array Nat) : Curve :=
  ⟨f,q.map (entry f)⟩

structure Row where
  id : Vec
  p : Nat
  r : Nat
  s : Nat
  u : Nat

@[inline] def row (c : Coeff) (e : Entry) : Row :=
  ⟨e.index,dot c.x e.f1,dot c.y e.f2,dot c.z e.f2,dot c.w e.f4⟩

structure Bounds where
  best : Nat
  b : Nat
  c : Nat
  d : Nat
  rows : List Row

def empty : Bounds := ⟨0,0,0,0,[]⟩

@[inline] def update (s : Bounds) (a : Row) : Bounds :=
  ⟨max s.best (a.p+2*a.r+2*a.s+3*a.u),
   max s.b (a.r+a.u),max s.c (a.s+a.u),max s.d a.u,a::s.rows⟩

def scan (c : Coeff) : List Entry → Bounds → Bounds
  | [],s => s
  | e::es,s => scan c es (update s (row c e))

@[inline] def component (second : Bool) (a : Row) := if second then a.s else a.r

@[inline] def pairTerm (f : Array Nat) (w : Vec) (a b : Row) : Nat :=
  2*joint w f a.id b.id + b.u

def inner (f : Array Nat) (w : Vec) (second : Bool) (a : Row) (top : Nat) :
    List Row → Nat → Nat
  | [],best => best
  | b::bs,best =>
    if top ≤ best then best else
    if component second a + component second b + b.u ≤ best then
      inner f w second a top bs best
    else inner f w second a top bs (max best (pairTerm f w a b))

def improve (f : Array Nat) (c : Coeff) (s : Bounds) (a : Row) (best : Nat) : Nat :=
  if a.p+a.r+a.s+a.u+s.b+s.c ≤ best then best else
  let r := inner f c.y false a (a.r+s.b) s.rows (2*a.r+a.u)
  if a.p+a.u+r+a.s+s.c ≤ best then best else
  let t := inner f c.z true a (a.s+s.c) s.rows (2*a.s+a.u)
  max best (a.p+a.u+r+t)

def finish (f : Array Nat) (c : Coeff) (s : Bounds) : List Row → Nat → Nat
  | [],best => best
  | a::as,best => finish f c s as (improve f c s a best)

def maximum (c : Coeff) (curve : Curve) : Nat :=
  let s := scan c curve.data empty
  finish curve.f c s s.rows s.best + s.d

def total (c : Coeff) (curves : List Curve) : Nat :=
  (curves.map (maximum c)).sum

/-! Input files supply witnesses only. The proof requires coverage of
every candidate, and a strict inequality for every selected witness. -/

def mirror (a : Vec) : Vec := ⟨a.v2,a.v3,a.v0,a.v1,a.v4,a.v6,a.v5,a.v7⟩

def key (x : Vec) : Nat :=
  10000000*x.v0 + 1000000*x.v1 + 100000*x.v2 + 10000*x.v3 +
  1000*x.v4 + 100*x.v5 + 10*x.v6 + x.v7

def primary (sym : Bool) (x : Vec) : Bool := !sym || decide (key x ≤ key (mirror x))
def required (sym : Bool) (x y : Vec) : Bool :=
  !sym || key x != key (mirror x) || decide (key y ≤ key (mirror y))

def number (s : String) : Nat := s.toNat?.getD 0
def code (s : String) : Vec :=
  let ds := s.toList.map (fun c => c.toNat - 48)
  vector (fun i => ds.getD i (ds.getD 4 1))
def vectorOf (xs : List String) : Vec := vector (fun i => number (xs.getD i "0"))

structure Hint where
  index : Vec
  cut : Nat
  weights : Vec
  deriving Repr

structure Record where
  main : Hint
  changes : List Hint
  deriving Repr

def parseLine (records : List Record) (s : String) : List Record :=
  let words := (s.trimAscii.toString.splitOn " ").filter (fun w => !w.isEmpty)
  match words, records with
  | "-"::y::t::ws, r::rs => ⟨r.main,⟨code y,number t,vectorOf ws⟩::r.changes⟩ :: rs
  | x::t::ws, _ => ⟨⟨code x,number t,vectorOf ws⟩,[]⟩ :: records
  | _, _ => records

def parse (source : String) : List Record := (source.splitOn "\n").foldl parseLine []

def adjustment (i : Nat) := [0,8415,8866,9387,10000,10732,11628,12754,14229].getD i 0

def defaultW (x y v : Vec) : Vec := vector fun i =>
  let d := 5000*(11-lane x i)
  (lane v i * adjustment (lane y i) + d/2)/d

def witness (r : Record) (x y : Vec) : Nat × Vec :=
  match r.changes.find? (fun h => h.index == y) with
  | none => (5,defaultW x y r.main.weights)
  | some h => (h.cut,h.weights)

def oneCoeff (x w : Vec) : Coeff :=
  ⟨vector (fun i => 4*lane w i*(10-lane x i)),vector (fun i => 2*lane w i),
   vector (fun _ => 0), vector (fun _ => 0)⟩

def twoCoeff (x y w : Vec) : Coeff :=
  ⟨vector (fun i => 4*lane w i*((10-lane x i)*(12-lane y i)-1)),
   vector (fun i => 2*lane w i*(12-lane y i)),vector (fun i => 2*lane w i*(10-lane x i)),w⟩

def oneDen (x w : Vec) := dot w (vector (fun i => 11-lane x i))
def twoDen (x y w : Vec) := dot w (vector (fun i => (11-lane x i)*(13-lane y i)))

def high (w : Vec) (q : List Vec) := q.foldl (fun a z => max a (dot w z)) 0

structure Prices where
  gap : Nat
  curves : List Curve

structure Registry where
  one3 : Prices
  one4 : Prices
  two5 : Prices
  two6 : Prices
  two7 : Prices

def single (t : Prices) (x w : Vec) : Bool :=
  decide (total (oneCoeff x w) t.curves < 4*t.gap*oneDen x w)

def paired (t : Prices) (q : List Vec) (x y w : Vec) : Bool :=
  decide (total (twoCoeff x y w) t.curves + 4*t.gap*high w q < 4*t.gap*twoDen x y w)

def pickOne (reg : Registry) (i : Nat) := if i = 4 then reg.one4 else reg.one3
def pickTwo (reg : Registry) (i : Nat) :=
  if i = 7 then reg.two7 else if i = 6 then reg.two6 else reg.two5

def checkRecord (reg : Registry) (q : List Vec) (sym : Bool) (x : Vec) (r : Record) : Bool :=
  if r.main.cut = 0 then
    q.all fun y => if required sym x y then
      let z := witness r x y
      paired (pickTwo reg z.1) q x y z.2
    else true
  else single (pickOne reg r.main.cut) x r.main.weights

def verifyX (reg : Registry) (q : List Vec) (sym : Bool) (rs : List Record) (x : Vec) : Bool :=
  if primary sym x then
    match rs.find? (fun r => r.main.index == x) with
    | none => false
    | some r => checkRecord reg q sym x r
  else true

def verify (reg : Registry) (q : List Vec) (sym : Bool) (rs : List Record) : Bool :=
  q.all (verifyX reg q sym rs)

end Weighted
