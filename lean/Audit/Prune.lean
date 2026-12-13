import Audit.Patterns

/-! A verified version of the partial-sum pruning in II.2. Cells absent
from H have no effect on comparison, including the equality test. -/
namespace OddCover.Low
open OddCover.Grid

def under (H : List Cell) (v w : Profile) : Bool :=
  H.all fun x => decide (v x ≤ w x)

theorem under_iff {H : List Cell} {v w : Profile} : under H v w = true ↔ Below H v w := by
  simp [under, List.all_eq_true, Below]

def Incomp (H : List Cell) (v w : Profile) := ¬ Below H v w ∧ ¬ Below H w v

def insertProfile (H : List Cell) (v : Profile) (L : List Profile) : List Profile :=
  if L.any (under H v) then L else v :: L.filter (fun w => !(under H w v))

def prune (H : List Cell) : List Profile → List Profile
  | [] => []
  | v :: vs => insertProfile H v (prune H vs)

structure Frontier (H : List Cell) (full kept : List Profile) : Prop where
  sound : ∀ v ∈ kept, v ∈ full
  dominates : ∀ u ∈ full, ∃ v ∈ kept, Below H u v
  antichain : kept.Pairwise (Incomp H)

variable {H : List Cell} {full kept : List Profile}

theorem below_self (H : List Cell) (v : Profile) : Below H v v := fun _ _ => Nat.le_refl _

theorem insert_frontier (prev : Frontier H full kept) (v : Profile) :
    Frontier H (v :: full) (insertProfile H v kept) := by
  unfold insertProfile
  split
  · next h =>
    refine ⟨fun w hw => List.mem_cons_of_mem _ (prev.sound w hw), ?_, prev.antichain⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · obtain ⟨w, hw, bd⟩ := List.any_eq_true.mp h
      exact ⟨w,hw,under_iff.mp bd⟩
    exact prev.dominates u hu
  · next h =>
    refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,prev.antichain.filter _⟩⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (prev.sound w (List.mem_filter.mp hw).1)
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨u,List.mem_cons_self,below_self _ _⟩
      obtain ⟨w, hw, uw⟩ := prev.dominates u hu
      by_cases wv : under H w v = true
      · exact ⟨v,List.mem_cons_self,uw.trans (under_iff.mp wv)⟩
      exact ⟨w,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw,by simp [wv]⟩),uw⟩
    · intro w hw
      obtain ⟨mem,ok⟩ := List.mem_filter.mp hw
      refine ⟨fun vw => h (List.any_eq_true.mpr ⟨w,mem,under_iff.mpr vw⟩),?_⟩
      intro wv
      simp [under_iff.mpr wv] at ok

theorem prune_frontier (H : List Cell) (L : List Profile) : Frontier H L (prune H L) := by
  induction L with
  | nil => exact ⟨fun _ h => h,(fun _ h => nomatch h),List.Pairwise.nil⟩
  | cons v vs ih => exact insert_frontier ih v

theorem add_mono {v w : Profile} (vw : Below H v w) (e : Nat) (y : Cell) :
    Below H (addMask e y v) (addMask e y w) := by
  intro x hx
  have := vw x hx
  unfold addMask
  split <;> omega

def nextLayer (H : List Cell) (e : Nat) (L : List Profile) :=
  H.flatMap fun y => L.map (addMask e y)

def enumerate (H : List Cell) : List Nat → List Profile
  | [] => [fun _ => 0]
  | e :: es => prune H (nextLayer H e (enumerate H es))

theorem layer_frontier (prev : Frontier H full kept) (e : Nat) :
    Frontier H (nextLayer H e full) (prune H (nextLayer H e kept)) := by
  have now := prune_frontier H (nextLayer H e kept)
  refine ⟨?_,?_,now.antichain⟩
  · intro v hv
    obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp (now.sound _ hv)
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    exact List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨u,prev.sound u hu,rfl⟩⟩
  · intro v hv
    obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,hw,uw⟩ := prev.dominates _ hu
    obtain ⟨t,ht,wt⟩ := now.dominates (addMask e y w)
      (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨w,hw,rfl⟩⟩)
    exact ⟨t,ht,(add_mono uw e y).trans wt⟩

theorem enumerate_frontier (H : List Cell) (es : List Nat) :
    Frontier H (patterns H es) (enumerate H es) := by
  induction es with
  | nil =>
    exact ⟨fun _ h => h,fun v h => ⟨v,h,below_self _ _⟩,by simp [enumerate]⟩
  | cons e es ih => exact layer_frontier ih e

theorem antichain_unique (ac : kept.Pairwise (Incomp H)) {u v : Profile}
    (hu : u ∈ kept) (hv : v ∈ kept) (uv : Below H u v) : u = v := by
  induction kept with
  | nil => simp at hu
  | cons a L ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp ac
    rcases List.mem_cons.mp hu with h | hu <;> rcases List.mem_cons.mp hv with g | hv
    · exact h.trans g.symm
    · subst u
      exact False.elim ((head v hv).1 uv)
    · subst v
      exact False.elim ((head u hu).2 uv)
    exact ih rest hu hv

theorem Frontier.maximal (hf : Frontier H full kept) {v : Profile} (hv : v ∈ kept) :
    Maximal H full v := by
  refine ⟨hf.sound v hv,?_⟩
  intro w hw vw
  obtain ⟨t,ht,wt⟩ := hf.dominates w hw
  have eq := antichain_unique hf.antichain hv ht (vw.trans wt)
  rw [eq]
  exact wt

def Candidates (s : Layout) := enumerate (cells s) divisors

theorem candidate_maximal {s : Layout} {v : Profile} (h : v ∈ Candidates s) :
    Maximal (cells s) (patterns (cells s) divisors) v :=
  (enumerate_frontier _ _).maximal h

theorem necessary_candidates {C : List Row} (ok : Allowed 7 C) (cover : Covers C)
    (few : Uses 7 C ≤ 5) :
    ∃ s ∈ representatives, ∃ R : Cell → List Row,
      (∀ x ∈ cells s, Later (R x) ∧ Covers (R x)) ∧
      ∀ d : Nat, ∃ v ∈ Candidates s, ∀ x ∈ cells s, Uses d (R x) ≤ v x ∧ v x ≤ 8 := by
  obtain ⟨s,rep,R,cov,h⟩ := necessary_template ok cover few
  refine ⟨s,rep,R,cov,?_⟩
  intro d
  obtain ⟨u,hu,bd⟩ := h d
  obtain ⟨v,hv,uv⟩ := (enumerate_frontier _ _).dominates u hu.1
  exact ⟨v,hv,fun x hx => ⟨Nat.le_trans (bd x hx).1 (uv x hx),
    profile_bound (candidate_maximal (s := s) hv).1 _⟩⟩

#print axioms OddCover.Low.necessary_candidates
end OddCover.Low
