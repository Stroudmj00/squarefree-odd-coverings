import Audit.WideMass

/-! Lines parallel to three different axes cover at most eleven
positions with multiplicity for widths at most five. The total overlap beyond the first hit is
at most two, including when the three lines are concurrent. -/
namespace OddCover.Wide
open OddCover.Grid
set_option maxHeartbeats 1000000

theorem on_support {S : List Cell} (nd : S.Nodup) (g : Cell → Bool) (L : List Cell)
    (h : ∀ x ∈ S, g x = true → x ∈ L) :
    mass S (fun x => bit (g x)) ≤ L.length := by
  have eq : mass S (fun x => bit (g x)) = (S.filter g).length := by
    clear nd h
    unfold mass
    induction S with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      cases e : g x <;> simp [bit,Nat.add_comm]
  rw [eq]
  apply Low.length_of_subset (nd.sublist List.filter_sublist)
  exact fun x hx => h _ (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2

theorem unit_point {S : List Cell} (nd : S.Nodup) (y : Cell) : mass S (T y) ≤ 1 :=
  on_support nd (fun x => x == y) [y] (fun _ _ e => List.mem_singleton.mpr (eq_of_beq e))

theorem pair_mass {S : List Cell} {w : Nat} (hw : Width w) (sub : S.Sublist (Wide.box w)) (s : Stencil) :
    mass S (P s) ≤ w+6 := by
  have nd := (box_distinct hw).sublist sub
  have a := on_support nd (IJ s.xy)
    ((List.range w).map (fun k => ⟨s.xy.i,s.xy.j,k⟩)) (by
      intro x hx e
      have b := Wide.mem_box.mp (sub.subset hx)
      simp only [IJ,Bool.and_eq_true,beq_iff_eq] at e
      exact List.mem_map.mpr ⟨x.k,List.mem_range.mpr b.2.2,by rw [← e.1,← e.2]⟩)
  have b := on_support nd (IK s.xz)
    ((List.range 4).map (fun j => ⟨s.xz.i,j,s.xz.k⟩)) (by
      intro x hx e
      have b := Wide.mem_box.mp (sub.subset hx)
      simp only [IK,Bool.and_eq_true,beq_iff_eq] at e
      exact List.mem_map.mpr ⟨x.j,List.mem_range.mpr b.2.1,by rw [← e.1,← e.2]⟩)
  have c := on_support nd (JK s.yz)
    ((List.range 2).map (fun i => ⟨i,s.yz.j,s.yz.k⟩)) (by
      intro x hx e
      have b := Wide.mem_box.mp (sub.subset hx)
      simp only [JK,Bool.and_eq_true,beq_iff_eq] at e
      exact List.mem_map.mpr ⟨x.i,List.mem_range.mpr b.1,by rw [← e.1,← e.2]⟩)
  simp only [List.length_map,List.length_range] at a b c
  unfold P
  rw [plus,plus]
  have := Nat.add_le_add (Nat.add_le_add a b) c
  exact this

theorem overlap_point (s : Stencil) : ∃ y z : Cell,
    ∀ x, P s x - 1 ≤ T y x + T z x := by
  let a : Cell := ⟨s.xy.i,s.xy.j,s.xz.k⟩
  let b : Cell := ⟨s.xy.i,s.xy.j,s.yz.k⟩
  let c : Cell := ⟨s.xz.i,s.yz.j,s.xz.k⟩
  have xy (x : Cell) (h : IJ s.xy x) (g : IK s.xz x) :
      x = a ∧ s.xy.i = s.xz.i := by
    simp only [IJ,IK,Bool.and_eq_true,beq_iff_eq] at h g
    exact ⟨by unfold a;rw [← h.1,← h.2,← g.2],h.1.symm.trans g.1⟩
  have xz (x : Cell) (h : IJ s.xy x) (g : JK s.yz x) :
      x = b ∧ s.xy.j = s.yz.j := by
    simp only [IJ,JK,Bool.and_eq_true,beq_iff_eq] at h g
    exact ⟨by unfold b;rw [← h.1,← h.2,← g.2],h.2.symm.trans g.1⟩
  have yz (x : Cell) (h : IK s.xz x) (g : JK s.yz x) : x = c := by
    simp only [IK,JK,Bool.and_eq_true,beq_iff_eq] at h g
    unfold c;rw [← h.1,← g.1,← h.2]
  have aux (y z : Cell)
      (h : ∀ x, IJ s.xy x → IK s.xz x → x = y)
      (g : ∀ x, IJ s.xy x → JK s.yz x → x = z)
      (k : c = y ∨ c = z) :
      ∀ x, P s x - 1 ≤ T y x + T z x := by
    intro x
    have ab := h x
    have ac := g x
    have bc := yz x
    simp only [P,T,bit,beq_iff_eq]
    grind
  by_cases i : s.xy.i = s.xz.i
  · by_cases j : s.xy.j = s.yz.j
    · exact ⟨a,b,aux a b (fun x l m => (xy x l m).1) (fun x l m => (xz x l m).1)
        (.inl (by simp [a,c,i,j]))⟩
    · exact ⟨a,c,aux a c (fun x l m => (xy x l m).1)
        (fun x l m => (j (xz x l m).2).elim) (.inr rfl)⟩
  · exact ⟨c,b,aux c b (fun x l m => (i (xy x l m).2).elim)
      (fun x l m => (xz x l m).1) (.inl rfl)⟩

theorem overlap_mass {S : List Cell} (nd : S.Nodup) (s : Stencil) :
    mass S (fun x => P s x - 1) ≤ 2 := by
  obtain ⟨y,z,h⟩ := overlap_point s
  have m := mono (S := S) (fun x _ => h x)
  rw [plus] at m
  exact Nat.le_trans m (Nat.add_le_add (unit_point nd y) (unit_point nd z))

end OddCover.Wide
