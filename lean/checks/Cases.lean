import Audit.Search

/-! Optional branch counts. Reconstruct the profiles from scratch and
count the tests selected by the supplied hints. This does not repeat
the expensive weighted maximizations and is not a premise of the proof. -/
namespace CaseCounts
open OddCover.Search OddCover.Grid Weighted

def count (s : Layout) : Nat × Nat × Nat × Nat := Id.run do
  let q := listFor s
  let sym := symmetry s
  let rs := hints s
  let mut missing := 0
  let mut one := 0
  let mut two := 0
  for x in q do
    if primary sym x then
      match rs.find? (fun r => r.main.index == x) with
      | none => missing := missing + 1
      | some r =>
        if r.main.cut == 0 then
          two := two + (q.filter (required sym x)).length
        else
          one := one + 1
  return (q.length,missing,one,two)

def report (s : Layout) (tag : String) (n a b : Nat) : IO Unit := do
  let result := count s
  if result != (n,0,a,b) then
    throw (IO.userError s!"unexpected counts for {tag}: {result}")
  IO.println s!"{tag}  profiles {n}  missing 0  single {a}  paired {b}"

#eval report first "111010" 407 7 80613
#eval report second "111020" 344 262 28208
#eval report third "111021" 442 382 26520
#eval report fourth "011021" 527 527 0

end CaseCounts
