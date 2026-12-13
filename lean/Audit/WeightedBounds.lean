import Weighted

/-! Correctness of every early exit in the search. Bounds are on the
true mixed pair terms. The optional lower estimate need not itself be
optimal for the proof. -/
namespace Weighted
set_option maxHeartbeats 850000

def Peaks (s : Bounds) : Prop := ∀ a ∈ s.rows,
  a.r+a.u ≤ s.b ∧ a.s+a.u ≤ s.c ∧ a.u ≤ s.d

theorem keep (s : Bounds) (h : Peaks s) (a : Row) : Peaks (update s a) := by
  intro b mem
  simp only [update,List.mem_cons] at mem ⊢
  rcases mem with rfl|mem
  · omega
  obtain ⟨u,v,w⟩ := h b mem
  omega

theorem scan_peaks (c : Coeff) (es : List Entry) (s : Bounds) (h : Peaks s) :
    Peaks (scan c es s) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => rw [scan];exact ih _ (keep s h _)

theorem scan_has (c : Coeff) (es : List Entry) (s : Bounds) (a : Row) :
    a ∈ (scan c es s).rows ↔ a ∈ s.rows ∨ ∃ e ∈ es, row c e = a := by
  induction es generalizing s with
  | nil => simp [scan]
  | cons e es ih =>
    rw [scan,ih]
    simp only [update,List.mem_cons]
    grind

def Safe (f : Array Nat) (c : Coeff) (s : Bounds) : Prop :=
  ∀ a ∈ s.rows, ∀ b ∈ s.rows,
    pairTerm f c.y a b ≤ a.r+b.r+b.u ∧ pairTerm f c.z a b ≤ a.s+b.s+b.u

theorem inner_bound (f : Array Nat) (w : Vec) (axis : Bool) (a : Row)
    (top : Nat) (rows : List Row) (best : Nat)
    (le : ∀ b ∈ rows, pairTerm f w a b ≤ component axis a + component axis b + b.u)
    (cap : ∀ b ∈ rows, component axis a + component axis b + b.u ≤ top) :
    best ≤ inner f w axis a top rows best ∧
    ∀ b ∈ rows, pairTerm f w a b ≤ inner f w axis a top rows best := by
  induction rows generalizing best with
  | nil => simp [inner]
  | cons b bs ih =>
    have sub := fun n => ih n (fun _ h => le _ (List.mem_cons_of_mem _ h))
      (fun _ h => cap _ (List.mem_cons_of_mem _ h))
    rw [inner]
    split
    · next done =>
      exact ⟨Nat.le_refl _,fun r hr => Nat.le_trans (le r hr) (Nat.le_trans (cap r hr) done)⟩
    have head := le _ List.mem_cons_self
    split
    · next small =>
      obtain ⟨bnd,tail⟩ := sub best
      refine ⟨bnd,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · omega
      exact tail _ mem
    · obtain ⟨bnd,tail⟩ := sub (max best (pairTerm f w a b))
      refine ⟨by omega,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · omega
      exact tail _ mem

def target (f : Array Nat) (c : Coeff) (a b d : Row) :=
  a.p+a.u + pairTerm f c.y a b + pairTerm f c.z a d

theorem improve_mono (f : Array Nat) (c : Coeff) (s : Bounds) (a : Row) (best : Nat) :
    best ≤ improve f c s a best := by
  unfold improve
  split
  · exact Nat.le_refl _
  dsimp only
  split
  · exact Nat.le_refl _
  exact Nat.le_max_left _ _

theorem improve_bound {f : Array Nat} {c : Coeff} {s : Bounds} (peaks : Peaks s)
    (good : Safe f c s) {a b d : Row} (ha : a ∈ s.rows) (hb : b ∈ s.rows)
    (hd : d ∈ s.rows) (best : Nat) : target f c a b d ≤ improve f c s a best := by
  have u := (good a ha b hb).1
  have v := (good a ha d hd).2
  have b0 := (peaks b hb).1
  have d0 := (peaks d hd).2.1
  unfold improve target
  split
  · omega
  have r := (inner_bound f c.y false a (a.r+s.b) s.rows (2*a.r+a.u)
    (fun z hz => (good a ha z hz).1) (fun z hz => by
      have := (peaks z hz).1
      change a.r+z.r+z.u ≤ a.r+s.b
      omega)).2 b hb
  dsimp only
  split
  · omega
  have t := (inner_bound f c.z true a (a.s+s.c) s.rows (2*a.s+a.u)
    (fun z hz => (good a ha z hz).2) (fun z hz => by
      have := (peaks z hz).2.1
      change a.s+z.s+z.u ≤ a.s+s.c
      omega)).2 d hd
  omega

theorem finish_bound {f : Array Nat} {c : Coeff} {s : Bounds} (peaks : Peaks s)
    (good : Safe f c s) {b d : Row} (hb : b ∈ s.rows) (hd : d ∈ s.rows)
    (xs : List Row) (sub : ∀ a ∈ xs, a ∈ s.rows) (best : Nat) :
    best ≤ finish f c s xs best ∧ ∀ a ∈ xs, target f c a b d ≤ finish f c s xs best := by
  induction xs generalizing best with
  | nil => simp [finish]
  | cons a xs ih =>
    have q := improve_mono f c s a best
    obtain ⟨u,v⟩ := ih (fun _ h => sub _ (List.mem_cons_of_mem _ h)) (improve f c s a best)
    rw [finish]
    refine ⟨Nat.le_trans q u,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|mem
    · exact Nat.le_trans (improve_bound peaks good (sub _ List.mem_cons_self) hb hd best) u
    exact v _ mem

theorem maximum_bound {c : Coeff} {z : Curve}
    (safe : Safe z.f c (scan c z.data empty)) {a b g d : Entry}
    (ha : a ∈ z.data) (hb : b ∈ z.data) (hg : g ∈ z.data) (hd : d ∈ z.data) :
    target z.f c (row c a) (row c b) (row c g) + (row c d).u ≤ maximum c z := by
  let s := scan c z.data empty
  have peaks : Peaks s := scan_peaks c z.data empty (by intro r h;contradiction)
  have mem (e : Entry) (h : e ∈ z.data) : row c e ∈ s.rows :=
    (scan_has c z.data empty _).mpr (.inr ⟨e,h,rfl⟩)
  have main := (finish_bound peaks safe (mem b hb) (mem g hg) s.rows
    (fun _ h => h) s.best).2 _ (mem a ha)
  exact Nat.add_le_add main (peaks _ (mem d hd)).2.2

end Weighted
