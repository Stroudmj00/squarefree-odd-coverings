import Audit.Orientation

/-! Kernel-only implication from the identified finite checks to
the impossibility of at most five occurrences of modulus seven. -/
namespace OddCover.Search
open OddCover.Grid OddCover.Low OddCover.Anchor Weighted
set_option maxHeartbeats 1200000

def GridChecks : Prop :=
  check first = true ∧ check second = true ∧ check third = true ∧ check fourth = true

theorem all_checked (h : GridChecks) {s : Layout} (hs : s ∈ representatives) :
    check s = true := by
  change s ∈ [first,second,third,fourth] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem exclude_five (books : Cuts.Books) (checked : GridChecks) {C : List OddCover.Row}
    (ok : Allowed 7 C) (cover : Covers C) (few : Uses 7 C ≤ 5) : False := by
  obtain ⟨s,rep,R,caps,X,hx,Y,hy,Z,hz,geometry⟩ := necessary_windows ok cover few
  obtain ⟨cl,passed⟩ := Bool.and_eq_true_iff.mp (all_checked checked rep)
  obtain ⟨D,mem,inside,prim,need⟩ := orient rep cl X Y
  have windows (i : Nat) (hi : i ∈ eight) :
      Nonempty (Window (R (D i)) (lane (encode D X) i) (lane (encode D Y) i)
        (lane (encode D Z) i)) := by
    rw [encoded hi,encoded hi,encoded hi]
    obtain ⟨_,_,_,_,_,_,W,_,_⟩ := geometry _ (mem i)
    exact ⟨W⟩
  have actual (d : Nat) : ∃ a ∈ listFor s, ∀ i ∈ eight,
      Uses d (R (D i)) ≤ lane a i := by
    obtain ⟨v,hv,bound⟩ := caps d
    refine ⟨encode D v,inside _ hv,?_⟩
    intro i hi
    rw [encoded hi]
    exact (bound _ (mem i)).1
  let F : Frame (listFor s) (encode D X) (encode D Y) :=
    ⟨encode D Z,fun i => R (D i),fun i hi => Classical.choice (windows i hi),
      inside _ hx,inside _ hy,inside _ hz,q_small,q_positive,
      fun i _ => (geometry _ (mem i)).1,fun i _ => (geometry _ (mem i)).2.1,actual⟩
  exact no_frame books F passed prim need

theorem lower_of_checks (h : Cuts.Tables)
    (prices : Cuts.priceCheck = true) (grids : GridChecks) : LowerBound 7 6 := by
  intro C ok cover
  by_cases few : Uses 7 C ≤ 5
  · exact (exclude_five (Cuts.books_sound h prices) grids ok cover few).elim
  omega

#print axioms OddCover.Search.exclude_five
#print axioms OddCover.Search.lower_of_checks
end OddCover.Search
