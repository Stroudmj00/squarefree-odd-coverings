import Audit.Projection

/-! An upper bound for every projected column from the eight divisors
of 105. The choice of the digit for each individual mask is fixed
across all the low cells. The mask may disappear on the selected grid. -/
namespace OddCover.Low
open OddCover.Grid
variable {C : List Row}

def divisors : List Nat := [1,3,5,7,15,21,35,105]

theorem to_divisors {e : Nat} (he : e ∣ 105) : e ∈ divisors := by
  have hp := Nat.pos_of_dvd_of_pos he (by decide)
  by_cases h : e = 1
  · simp [divisors, h]
  · have hh := low_cases _ he (by omega)
    simp [divisors]
    exact Or.inr hh

def mask (F : Axes C) (d e : Nat) (x : Cell) : Bool :=
  let z := code C (d * e)
  decide ((3 ∣ e → F.i x.i = z % 3) ∧ (5 ∣ e → F.j x.j = z % 5) ∧
    (7 ∣ e → F.k x.k = z % 7))

def capacity (F : Axes C) (d : Nat) (x : Cell) : Nat :=
  (divisors.filter (fun e => mask F d e x)).length

theorem eight (F : Axes C) (d : Nat) (x : Cell) : capacity F d x ≤ 8 :=
  List.length_filter_le _ divisors

theorem length_of_subset {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (sub : ∀ n ∈ xs, n ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hd := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have small : ∀ n ∈ xs, n ∈ ys.erase x := by
      intro n h
      have neq : n ≠ x := by intro eq; subst n; exact hd.1 h
      exact (List.mem_erase_of_ne neq).mpr (sub n (by simp [h]))
    have step := ih hd.2 small
    rw [List.length_erase_of_mem hx] at step
    rw [List.length_cons]
    have := List.length_pos_of_mem hx
    omega

noncomputable def column (C : List Row) (b : Int) (d : Nat) : List Row :=
  (active C b).filter fun r => high r.modulus == d

theorem column_mem {b : Int} {r : Row} {d : Nat} :
    r ∈ column C b d ↔ r ∈ C ∧ Ready b r ∧ high r.modulus = d := by
  simp [column, mem_active, and_assoc]

theorem column_count (C : List Row) (b : Int) (d : Nat) :
    Uses d (restrictTo C b) = (column C b d).length := by
  unfold Uses restrictTo Stride.restrictTo
  rw [List.count_eq_length_filter, List.map_map, List.filter_map, List.length_map]
  rfl

theorem outside_seven {b : Int} {r : Row} (ready : Ready b r) : r.modulus ≠ 7 := by
  intro h
  apply ready.1
  rw [h]
  decide

theorem part_injective (ok : Allowed 7 C) (b : Int) (d : Nat) :
    ((column C b d).map fun r => part r.modulus).Nodup := by
  have ss : (column C b d).Sublist C := by
    classical
    exact List.Sublist.trans List.filter_sublist List.filter_sublist
  have keep : ((column C b d).map Row.modulus).filter (fun k => k != 7) =
      (column C b d).map Row.modulus := by
    apply List.filter_eq_self.mpr
    intro k hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
    exact bne_iff_ne.mpr (outside_seven (column_mem.mp hr).2.1)
  have ds := List.Nodup.sublist ((ss.map Row.modulus).filter (fun k => k != 7)) ok.2
  rw [keep] at ds
  unfold List.Nodup at ds ⊢
  rw [List.pairwise_map] at ds ⊢
  refine List.Pairwise.imp_of_mem ?_ ds
  intro r s hr hs neq eq
  apply neq
  have fr := factor r.modulus
  have fs := factor s.modulus
  rw [(column_mem.mp hr).2.2, eq] at fr
  rw [(column_mem.mp hs).2.2] at fs
  exact fr.symm.trans fs

theorem actual_mask (ok : Allowed 7 C) (F : Axes C) {x : Cell} (hx : x ∈ box)
    {d : Nat} {r : Row} (hr : r ∈ column C (base F x) d) :
    mask F d (part r.modulus) x = true := by
  obtain ⟨mem, ready, key⟩ := column_mem.mp hr
  have ne := outside_seven ready
  have prod := factor r.modulus
  rw [key] at prod
  obtain ⟨t, hit⟩ := ready.2
  obtain ⟨di,dj,dk⟩ := digits F hx t
  have det := determined ok mem rfl ne
  unfold mask
  rw [prod, ← det]
  apply decide_eq_true
  exact ⟨fun h => Int.natCast_inj.mp (di.symm.trans (digit_of_hit hit
      (Nat.dvd_trans h (Nat.gcd_dvd_left _ _)))),
    fun h => Int.natCast_inj.mp (dj.symm.trans (digit_of_hit hit
      (Nat.dvd_trans h (Nat.gcd_dvd_left _ _)))),
    fun h => Int.natCast_inj.mp (dk.symm.trans (digit_of_hit hit
      (Nat.dvd_trans h (Nat.gcd_dvd_left _ _))))⟩

theorem projected_count (ok : Allowed 7 C) (F : Axes C) {x : Cell} (hx : x ∈ box) (d : Nat) :
    Uses d (restrictTo C (base F x)) ≤ capacity F d x := by
  rw [column_count, ← List.length_map (fun r : Row => part r.modulus)]
  apply length_of_subset (part_injective ok _ _)
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact List.mem_filter.mpr ⟨to_divisors (part_dvd _), actual_mask ok F hx hr⟩

/-- A necessary condition on every counterexample, now stated on actual
covers of the integers in each remaining cell. -/
theorem projected_template (ok : Allowed 7 C) (cover : Covers C) (few : Uses 7 C ≤ 5) :
    ∃ (F : Axes C) (w : Witness), w.source ∈ representatives ∧
      w.perm.Perm [0,1,2,3] ∧ ((cells w.source).map (image w)).Nodup ∧
      ∀ x ∈ cells w.source, image w x ∈ box ∧
        ∃ R : List Row, Later R ∧ Covers R ∧
        ∀ d : Nat, Uses d R ≤ capacity F d (image w x) ∧ capacity F d (image w x) ≤ 8 := by
  obtain ⟨F,w,rep,perm,inj,h⟩ := reduce_cover ok cover few
  refine ⟨F,w,rep,perm,inj,?_⟩
  intro x hx
  obtain ⟨inside,cov⟩ := h x hx
  exact ⟨inside, restrictTo C (base F (image w x)), projected_later ok _,
    projected_cover ok cov, fun d => ⟨projected_count ok F inside d, eight _ _ _⟩⟩

#print axioms OddCover.Low.projected_template
end OddCover.Low
