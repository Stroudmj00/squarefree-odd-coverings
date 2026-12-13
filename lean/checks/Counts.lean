import Audit.Prune
/-! Optional numerical checks in paper order. These #eval commands are
outside the proof. Run one at a time with a single Lean thread. -/
open OddCover.Low OddCover.Grid
#eval (Candidates ⟨1,1,1,0,1,0⟩).length
#eval (Candidates ⟨1,1,1,0,2,0⟩).length
#eval (Candidates ⟨1,1,1,0,2,1⟩).length
#eval (Candidates ⟨0,1,1,0,2,1⟩).length
