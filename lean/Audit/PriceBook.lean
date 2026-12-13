import Audit.Rescale
import Audit.CutCheck

/-! Construction at a suffix cut. Chords start at the first knot
and each subsequent increase of slope contributes one hinge. -/
namespace OddCover.Cuts
open OddCover.Ledger OddCover.Intervals

def slopeLo (a b : Node) : Int := (b.lo-a.hi) / ((b.x-a.x : Nat) : Int)
def slopeHi (a b : Node) : Int := up (b.hi-a.lo) ((b.x-a.x : Nat) : Int)
def hingeRay (m h : Nat) (c : Int) := make m fun x => c*((x-h : Nat) : Int)

def pieces (m : Nat) (prev : Int) (a : Node) : List Node → List Ray
  | [] => []
  | b::bs => hingeRay m a.x (slopeHi a b-prev) :: pieces m (slopeLo a b) b bs

def startBook (m : Nat) : List Node → Book
  | [] => ⟨scale,0,[]⟩
  | a::ns => ⟨scale,a.hi,pieces m 0 a ns⟩

def wellSpaced (m : Nat) (a : Node) : List Node → Bool
  | [] => a.x == m
  | b::bs => decide (a.x < b.x) && wellSpaced m b bs

def ordered (m : Nat) : List Node → Bool
  | [] => false
  | a::ns => (a.x == 1) && wellSpaced m a ns

/-- A route has its outermost (smallest) prime at its head. -/
def through (m : Nat) : List Nat → List Node → Book
  | [],ns => startBook m ns
  | p::ps,ns => carry m p (threshold p) (through (2*m) ps ns)

def approved (m : Nat) : List Nat → List Node → Bool
  | [],ns => ordered m ns
  | p::ps,ns => Sieve.prime p && approved (2*m) ps ns &&
    permit m p (threshold p) (through (2*m) ps ns)

def factor : Int := 10^15

def book (m : Nat) (ps : List Nat) (ns : List Node) : Book :=
  compress m factor (through m ps ns)

def auditBook (m : Nat) (ps : List Nat) (ns : List Node) : Bool :=
  let raw := through m ps ns
  let out := compress m factor raw
  approved m ps ns && checkReduce m factor raw &&
    (out.rays.all Ray.test && decide (out.scale = 1000000000 ∧ 0 ≤ out.base ∧ out.base ≤ out.scale))

def one3 := book 16 [13,17] nodes3
def one4 := book 16 [13,17,19] nodes4
def two5 := book 32 [17,19,23] nodes5
def two6 := book 32 [17,19,23,29] nodes6
def two7 := book 32 [17,19,23,29,31] nodes7

end OddCover.Cuts
