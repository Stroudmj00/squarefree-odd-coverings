import Audit.Rounds

/-! The implication (I.3) ⇒ (I.4), by path prices on a finite support.
There is no requirement that the largest entries of different columns
occur in the same cells. -/
namespace OddCover.Compare
open OddCover.Path OddCover.Recursion

def excess (L : List Nat) (a : Nat) := (L.map (fun l => l - a)).sum

theorem excess_eq {js : List Nat} (nd : js.Nodup) {i : Nat} (mem : i ∈ js)
    (L : List Nat) (a : Nat) : hinge (L.map (endpoint js)) i a = excess L a := by
  unfold hinge excess
  rw [List.map_map]
  simp only [Function.comp_def,value nd,if_pos mem]

theorem hinge_single {T : List Counts} {t : Counts} (h : t ∈ T) (i a : Nat) :
    t i - a ≤ hinge T i a := by
  induction T with
  | nil => simp at h
  | cons y ys ih =>
    unfold hinge
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

theorem within_sum (L : List Nat) : ∀ l ∈ L, l ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    intro l mem
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|mem
    · omega
    have := ih l mem
    omega

theorem covered_cost {F : Counts → Rat} (hf : Shape F) (T : List Counts)
    (ms : List Nat) (finish : ∀ t ∈ T, Below t (run origin ms))
    (cov : ∀ t ∈ T, 1 ≤ F t) :
    (T.length : Rat) ≤ (T.length : Rat) * F origin + paid F T origin ms := by
  induction T with
  | nil =>
    change (0 : Rat) ≤ 0 * _ + 0
    grind only
  | cons t T ih =>
    have c := cov t List.mem_cons_self
    have a := path_bound F (path_inc hf) t origin ms (fun _ => Nat.zero_le _)
      (finish t List.mem_cons_self)
    have b := ih (fun _ h => finish _ (List.mem_cons_of_mem _ h))
      (fun _ h => cov _ (List.mem_cons_of_mem _ h))
    unfold paid at *
    rw [List.length_cons,Rat.natCast_add,List.map_cons,List.sum_cons]
    change (T.length : Rat) + 1 ≤ ((T.length : Rat)+1) * _ + _
    grind only

theorem hinge_bound {F : Counts → Rat} (hf : Shape F) (T : List Counts)
    (L js : List Nat) (nd : js.Nodup) (size : T.length = L.length)
    (support : ∀ t ∈ T, ∀ i, i ∉ js → t i = 0)
    (major : ∀ i ∈ js, ∀ a, hinge T i a ≤ excess L a)
    (cov : ∀ t ∈ T, 1 ≤ F t) :
    (T.length : Rat) ≤ (L.map (fun a => F (endpoint js a))).sum := by
  let Y := L.map (endpoint js)
  have cmp (i : Nat) (h : i ∈ js) (a : Nat) : hinge T i a ≤ hinge Y i a := by
    rw [show Y = L.map (endpoint js) by rfl,excess_eq nd h]
    exact major i h a
  have yend (i : Nat) (mem : i ∈ js) (y : Counts) (h : y ∈ Y) :
      y i ≤ endpoint js L.sum i := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    rw [value nd,value nd,if_pos mem,if_pos mem]
    exact within_sum L l hl
  have finish (t : Counts) (ht : t ∈ T) : Below t (endpoint js L.sum) := by
    intro i
    by_cases mem : i ∈ js
    · have e := cmp i mem (endpoint js L.sum i)
      rw [hinge_zero (yend i mem)] at e
      have z := Nat.le_trans (hinge_single ht _ _) e
      omega
    rw [support _ ht i mem]
    exact Nat.zero_le _
  have step := common_path hf nd cmp (rounds js L.sum) (moves_in js _)
    (fun i h => ⟨fun t ht => finish t ht i,yend i h⟩)
  have base := covered_cost hf T (rounds js L.sum) finish cov
  rw [← benchmark F js L L.sum (within_sum L),← size]
  exact Rat.le_trans base (Rat.add_le_add_left.mpr step)

theorem majorization {F : Counts → Rat} (hf : Shape F) (T : List Counts)
    (L js : List Nat) (nd : js.Nodup) (size : T.length = L.length)
    (support : ∀ t ∈ T, ∀ i, i ∉ js → t i = 0)
    (major : ∀ i ∈ js, ∀ a, hinge T i a ≤ excess L a)
    (cov : ∀ t ∈ T, 1 ≤ F t) :
    (T.length : Rat) ≤ (L.map (fun a => F (fun _ => a))).sum := by
  refine Rat.le_trans (hinge_bound hf T L js nd size support major cov) ?_
  clear support major cov size
  induction L with
  | nil => exact Rat.le_refl
  | cons a L ih =>
    have h := hf.mono (endpoint js a) (fun _ => a) (by
      intro j
      change endpoint js a j ≤ a
      rw [value nd]
      split <;> omega)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    grind only

#print axioms OddCover.Compare.majorization
end OddCover.Compare
