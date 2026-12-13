import Audit.CertifiedBook
import Weighted

/-! The numerical search reads the author's proposed weights. Every
profile is generated from the proved pruning algorithm. Padding repeats
an existing cell, so even a nonzero padding weight would be harmless. -/
namespace OddCover.Search
open OddCover.Ledger OddCover.Grid OddCover.Low Weighted

def digits (s : Layout) (i : Nat) : Cell :=
  (cells s).getD i ((cells s).getD 4 ⟨0,0,0⟩)

def encode (D : Nat → Cell) (u : Profile) : Vec := vector (fun i => u (D i))

def listFor (s : Layout) := (Candidates s).map (encode (digits s))

def values (f : Ray) : Array Nat :=
  ((List.range 33).map (fun i => (f.eval i).toNat)).toArray

def prices (q : List Vec) (T : Book) : Weighted.Prices :=
  ⟨(T.scale-T.base).toNat,T.rays.map fun f => prepare q (values f)⟩

def registry (q : List Vec) : Registry :=
  ⟨prices q Cuts.one3,prices q Cuts.one4,prices q Cuts.two5,prices q Cuts.two6,prices q Cuts.two7⟩

def first : Layout := ⟨1,1,1,0,1,0⟩
def second : Layout := ⟨1,1,1,0,2,0⟩
def third : Layout := ⟨1,1,1,0,2,1⟩
def fourth : Layout := ⟨0,1,1,0,2,1⟩

def hints1 := parse (include_str "../../certificates/tau-seven/111010.txt")
def hints2 := parse (include_str "../../certificates/tau-seven/111020.txt")
def hints3 := parse (include_str "../../certificates/tau-seven/111021.txt")
def hints4 := parse (include_str "../../certificates/tau-seven/011021.txt")

def hints (s : Layout) :=
  if s = first then hints1 else if s = second then hints2 else if s = third then hints3 else hints4

def symmetry (s : Layout) := decide (s = first)

def closed (sym : Bool) (q : List Vec) : Bool :=
  !sym || q.all fun x => q.any fun y => decide (mirror x = y)

def check (s : Layout) : Bool :=
  let q := listFor s
  closed (symmetry s) q && verify (registry q) q (symmetry s) (hints s)

end OddCover.Search
