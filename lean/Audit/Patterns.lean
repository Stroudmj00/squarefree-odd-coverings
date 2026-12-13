import Audit.Relabel

/-! Simultaneous domination by a maximal sum of eight masks on a canonical
template. The finite list below is a specification, not an efficient enumerator. -/
namespace OddCover.Low
open OddCover.Grid
abbrev Profile := Cell → Nat

def addMask (e : Nat) (y : Cell) (v : Profile) : Profile :=
  fun x => if shared e x y then v x + 1 else v x

def patterns (H : List Cell) : List Nat → List Profile
  | [] => [fun _ => 0]
  | e :: es => H.flatMap fun y => (patterns H es).map (addMask e y)

def Below (H : List Cell) (u v : Profile) : Prop := ∀ x ∈ H, u x ≤ v x

theorem Below.trans {H : List Cell} {u v w : Profile}
    (uv : Below H u v) (vw : Below H v w) : Below H u w :=
  fun x hx => Nat.le_trans (uv x hx) (vw x hx)

def Maximal (H : List Cell) (L : List Profile) (u : Profile) :=
  u ∈ L ∧ ∀ v ∈ L, Below H u v → Below H v u

theorem extend_maximal {H : List Cell} {u : Profile} {L : List Profile}
    (ex : ∃ v ∈ L, Below H u v) : ∃ v, Maximal H L v ∧ Below H u v := by
  classical
  induction L with
  | nil => simp at ex
  | cons a L ih =>
    by_cases tail : ∃ v ∈ L, Below H u v
    · obtain ⟨v,⟨mem,top⟩,bound⟩ := ih tail
      by_cases strict : Below H v a ∧ ¬ Below H a v
      · refine ⟨a, ⟨by simp, ?_⟩, bound.trans strict.1⟩
        intro w hw aw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact aw
        exact False.elim (strict.2 (aw.trans (top w hw (strict.1.trans aw))))
      · refine ⟨v, ⟨by simp [mem], ?_⟩, bound⟩
        intro w hw vw
        rcases List.mem_cons.mp hw with h | hw
        · subst w
          exact Classical.byContradiction fun h => strict ⟨vw,h⟩
        exact top w hw vw
    · obtain ⟨v,hv,bound⟩ := ex
      rcases List.mem_cons.mp hv with h | hv
      · subst v
        refine ⟨a, ⟨by simp, ?_⟩, bound⟩
        intro w hw aw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact aw
        exact False.elim (tail ⟨w,hw,bound.trans aw⟩)
      exact False.elim (tail ⟨v,hv,bound⟩)

theorem profile_bound {H : List Cell} {es : List Nat} {v : Profile}
    (mem : v ∈ patterns H es) (x : Cell) : v x ≤ es.length := by
  induction es generalizing v with
  | nil =>
    simp only [patterns, List.mem_singleton] at mem
    subst v
    exact Nat.le_refl _
  | cons e es ih =>
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    have := ih hw
    unfold addMask
    rw [List.length_cons]
    split <;> omega

variable {C : List Row} {w : Witness}

theorem nonempty_rep {s : Layout} (hs : s ∈ representatives) : ∃ x, x ∈ cells s := by
  have all : representatives.all (fun r => decide (0 < (cells r).length)) = true := by
    decide +kernel
  exact List.exists_mem_of_length_pos (of_decide_eq_true (List.all_eq_true.mp all s hs))

theorem one_location (F : Axes C) (d : Nat) (rep : w.source ∈ representatives)
    (p : w.perm.Perm [0,1,2,3]) (inside : ∀ x ∈ cells w.source, image w x ∈ box)
    {e : Nat} (he : e ∈ divisors) :
    ∃ y ∈ cells w.source, ∀ x ∈ cells w.source, matchesMask F w d x e = true → shared e x y := by
  by_cases ex : ∃ y ∈ cells w.source, matchesMask F w d y e = true
  · obtain ⟨y,hy,my⟩ := ex
    refine ⟨y,hy,?_⟩
    intro x hx mx
    exact shared_image p he (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1
      (mask_shared (inside x hx) (inside y hy) mx my)
  obtain ⟨y,hy⟩ := nonempty_rep rep
  exact ⟨y,hy,fun x hx mx => False.elim (ex ⟨x,hx,mx⟩)⟩

theorem sum_locations (F : Axes C) (d : Nat) (rep : w.source ∈ representatives)
    (p : w.perm.Perm [0,1,2,3]) (inside : ∀ x ∈ cells w.source, image w x ∈ box)
    (es : List Nat) (sub : ∀ e ∈ es, e ∈ divisors) :
    ∃ v ∈ patterns (cells w.source) es, ∀ x ∈ cells w.source,
      (es.filter (matchesMask F w d x)).length ≤ v x := by
  induction es with
  | nil => exact ⟨fun _ => 0, by simp [patterns], fun _ _ => Nat.le_refl _⟩
  | cons e es ih =>
    obtain ⟨v,hv,cap⟩ := ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))
    obtain ⟨y,hy,share⟩ := one_location F d rep p inside (sub e (by simp))
    refine ⟨addMask e y v, List.mem_flatMap.mpr
      ⟨y,hy,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,?_⟩
    intro x hx
    have bd := cap x hx
    rw [List.filter_cons]
    unfold addMask
    split
    · next h => rw [if_pos (share x hx h), List.length_cons]; omega
    · split <;> omega

def Feasible (s : Layout) : Prop :=
  ∃ R : Cell → List Row, (∀ x ∈ cells s, Later (R x) ∧ Covers (R x)) ∧
    ∀ d : Nat, ∃ v, Maximal (cells s) (patterns (cells s) divisors) v ∧
      ∀ x ∈ cells s, Uses d (R x) ≤ v x ∧ v x ≤ 8

/-- The quantifier order is important. For each residual modulus a single
maximal profile works for every cell, including when the two axes swap. -/
theorem necessary_template (ok : Allowed 7 C) (cover : Covers C) (few : Uses 7 C ≤ 5) :
    ∃ s ∈ representatives, Feasible s := by
  obtain ⟨F,w,rep,p,_,h⟩ := reduce_cover ok cover few
  let R := fun x => restrictTo C (base F (image w x))
  have inside := fun x hx => (h x hx).1
  refine ⟨w.source,rep,R,fun x hx =>
    ⟨projected_later ok _,projected_cover ok (h x hx).2⟩,?_⟩
  intro d
  obtain ⟨v,hv,bd⟩ := sum_locations F d rep p inside divisors (fun _ hx => hx)
  have cap : Below (cells w.source) (fun x => Uses d (R x)) v := by
    intro x hx
    have eq := bd x hx
    rw [relabeled_count] at eq
    exact Nat.le_trans (projected_count ok F (inside x hx) d) eq
  obtain ⟨u,hu,dominates⟩ := extend_maximal (H := cells w.source)
    (L := patterns (cells w.source) divisors) (u := fun x => Uses d (R x)) ⟨v,hv,cap⟩
  exact ⟨u,hu,fun x hx => ⟨dominates x hx,profile_bound hu.1 x⟩⟩

#print axioms OddCover.Low.necessary_template
end OddCover.Low
