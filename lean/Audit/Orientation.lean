import Audit.ExcludeFrame

/-! Orient a whole frame, not individual columns. The only symmetry used
by the search is certified by closure of the complete profile list. -/
namespace OddCover.Search
open OddCover.Grid OddCover.Low Weighted
set_option maxHeartbeats 600000

theorem represented {s : Layout} (hs : s ∈ representatives) (i : Nat) :
    digits s i ∈ cells s := by
  have all : (representatives.all fun r => decide (4 < (cells r).length)) = true :=
    by decide +kernel
  have size := of_decide_eq_true (List.all_eq_true.mp all s hs)
  unfold digits
  by_cases h : i < (cells s).length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact List.getElem_mem h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  simp only [Option.getD_none,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem size,
    Option.getD_some]
  exact List.getElem_mem size

theorem encoded {D : Nat → Cell} {X : Profile} {i : Nat} (hi : i ∈ eight) :
    lane (encode D X) i = X (D i) := lane_vector _ hi

theorem q_small {s : Layout} : ∀ v ∈ listFor s, Small v := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  intro i hi
  rw [encoded hi]
  exact profile_bound (candidate_maximal (s := s) hu).1 _

theorem q_positive {s : Layout} : ∀ v ∈ listFor s, ∀ i ∈ eight, 1 ≤ lane v i := by
  intro v hv i hi
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  rw [encoded hi]
  exact Anchor.positive_candidate hu _

def switch : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | 5 => 6
  | 6 => 5
  | i => i

theorem mirror_encode (D : Nat → Cell) (v : Profile) :
    encode (fun i => D (switch i)) v = mirror (encode D v) := rfl

theorem normal (sym : Bool) (x y : Vec) :
    (primary sym x = true ∧ required sym x y = true) ∨
    (sym = true ∧ primary sym (mirror x) = true ∧ required sym (mirror x) (mirror y) = true) := by
  have twice (v : Vec) : mirror (mirror v) = v := rfl
  cases sym <;> simp [primary,required,twice] <;> omega

theorem orient {s : Layout} (hs : s ∈ representatives)
    (cl : closed (symmetry s) (listFor s) = true) (X Y : Profile) :
    ∃ D : Nat → Cell, (∀ i, D i ∈ cells s) ∧
      (∀ A ∈ Candidates s, encode D A ∈ listFor s) ∧
      primary (symmetry s) (encode D X) = true ∧
      required (symmetry s) (encode D X) (encode D Y) = true := by
  have standard (A : Profile) (h : A ∈ Candidates s) :
      encode (digits s) A ∈ listFor s := List.mem_map_of_mem h
  rcases normal (symmetry s) (encode (digits s) X) (encode (digits s) Y) with h|⟨sym,h⟩
  · exact ⟨digits s,represented hs,standard,h⟩
  refine ⟨fun i => digits s (switch i),fun i => represented hs _,?_,h⟩
  intro A ha
  simp only [closed,sym,Bool.not_true,Bool.false_or] at cl
  obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp cl _ (standard A ha))
  rw [mirror_encode,of_decide_eq_true eq]
  exact hv

end OddCover.Search
