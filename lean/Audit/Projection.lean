import Audit.LowGrid
import Audit.Stride

/-! Specialize the arbitrary-stride restriction to a cell at 3, 5, 7. -/
namespace OddCover.Low

abbrev part := Stride.part 105
abbrev high := Stride.high 105
abbrev Ready := Stride.Ready 105
noncomputable abbrev active := Stride.active 105
noncomputable abbrev restrictRow := Stride.restrictRow 105
noncomputable abbrev restrictTo := Stride.restrictTo 105

theorem factor (m : Nat) : high m * part m = m := Stride.factor _ _
theorem part_dvd (m : Nat) : part m ∣ 105 := Stride.part_dvd _ _

theorem mem_active {C : List Row} {b : Int} {r : Row} :
    r ∈ active C b ↔ r ∈ C ∧ Ready b r := Stride.mem_active _

theorem project_hit {b t : Int} {r : Row} (hm : 1 < r.modulus)
    (sf : Squarefree r.modulus) (rd : Ready b r) (hit : Hits (b + 105*t) r) :
    Hits t (restrictRow b r) := Stride.project_hit 105 hm sf rd hit

abbrev Later := Stride.TailRows 105

theorem initial {C : List Row} (ok : Allowed 7 C) : Stride.TailRows 1 C :=
  fun r hr => ⟨(ok.1 r hr).1, (ok.1 r hr).2.1, (ok.1 r hr).2.2, Nat.coprime_one_right _⟩

theorem projected_later {C : List Row} (ok : Allowed 7 C) (b : Int) :
    Later (restrictTo C b) := Stride.restrict_tail 105 (initial ok) b

theorem projected_cover {C : List Row} {b : Int} (ok : Allowed 7 C)
    (hits : ∀ t : Int, ∃ r ∈ C, ¬ r.modulus ∣ 105 ∧ Hits (b + 105*t) r) :
    Covers (restrictTo C b) := Stride.restrict_cover 105 (initial ok) hits

#print axioms OddCover.Low.projected_cover
#print axioms OddCover.Low.projected_later
end OddCover.Low
