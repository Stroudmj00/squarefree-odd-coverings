import Audit.Window
import Audit.Rectangle

/-! Line and point budgets for the two anchored primes. Each original
row charges at most one selected line or one selected point. -/
namespace OddCover.Anchor
open OddCover.Low OddCover.Grid OddCover.Rect

def marks {α : Type} [DecidableEq α] (f : Row → α) (t : α) (L : List Row) :=
  (L.map f).count t

def line (R : List Row) (p d i : Nat) :=
  marks (fun r => r.residue % p) i (rowsAt R (d*p))

def dot (R : List Row) (d i j : Nat) := marks point (i,j) (rowsAt R (d*143))

theorem marks_mass {α : Type} [DecidableEq α] (f : Row → α) (L : List Row)
    {xs : List α} (nd : xs.Nodup) :
    Mass xs (fun x => marks f x L) ≤ L.length := by
  induction L with
  | nil =>
    clear nd
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih => simpa [Mass,marks] using ih
  | cons r rs ih =>
    have one : Mass xs (fun x => if f r == x then 1 else 0) ≤ 1 := by
      have eq : Mass xs (fun x => if f r == x then 1 else 0) = xs.count (f r) := by
        clear ih nd
        induction xs with
        | nil => rfl
        | cons a as ih =>
          unfold Mass at *
          rw [List.map_cons,List.sum_cons,ih,List.count_cons]
          by_cases h : f r = a
          · simp [h,Nat.add_comm]
          · simp [h,Ne.symm h]
      rw [eq]
      clear ih eq
      induction xs with
      | nil => simp
      | cons a as ih =>
        obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
        by_cases h : a = f r
        · rw [List.count_cons,← h,List.count_eq_zero_of_not_mem fresh]; simp
        · simpa [List.count_cons,h] using ih rest
    simp only [marks,List.map_cons,List.count_cons,List.length_cons] at ih ⊢
    rw [mass_add]
    exact Nat.add_le_add ih one

theorem mass_grid (is js : List Nat) (g : Nat × Nat → Nat) :
    Mass is (fun i => Mass js (fun j => g (i,j))) = Mass (grid is js) g := by
  induction is with
  | nil => simp [Mass,grid]
  | cons i is ih =>
    simp only [Mass,grid,List.flatMap_cons,List.map_cons,List.sum_cons,
      List.map_append,List.sum_append,List.map_map,Function.comp_def] at ih ⊢
    rw [ih]

theorem line_budget (R : List Row) (p d : Nat) {is : List Nat} (hi : is.Nodup) :
    Mass is (line R p d) ≤ Uses (d*p) R := by
  rw [← rows_length]
  exact marks_mass (fun r => r.residue % p) _ hi

theorem dot_budget (R : List Row) (d : Nat) {is js : List Nat} (hi : is.Nodup) (hj : js.Nodup) :
    Mass is (fun i => Mass js (dot R d i)) ≤ Uses (d*143) R := by
  rw [← rows_length]
  have h := marks_mass point (rowsAt R (d*143)) (grid_distinct hi hj)
  rw [← mass_grid] at h
  exact h

def budget (R : List Row) (d i j : Nat) :=
  Uses d R + line R 11 d i + (line R 13 d j + dot R d i j)

theorem line_cons (R : List Row) (p d i : Nat) (r : Row) :
    line (r::R) p d i = line R p d i +
      (if r.modulus = d*p ∧ r.residue % p = i then 1 else 0) := by
  by_cases h : r.modulus = d*p <;> simp [line,marks,rowsAt,List.count_cons,h]

theorem dot_cons (R : List Row) (d i j : Nat) (r : Row) :
    dot (r::R) d i j = dot R d i j +
      (if r.modulus = d*143 ∧ point r = (i,j) then 1 else 0) := by
  by_cases h : r.modulus = d*143 <;> simp [dot,marks,rowsAt,List.count_cons,h]

theorem budget_mono (r : Row) (R : List Row) (d i j : Nat) :
    budget R d i j ≤ budget (r::R) d i j := by
  unfold budget Uses
  rw [line_cons,line_cons,dot_cons,List.map_cons,List.count_cons]
  omega

theorem matched (r : Row) (R : List Row) (d i j : Nat) (hi : i < 11) (hj : j < 13)
    (h : Stride.Ready 143 (phase i j) r) (eq : Stride.high 143 r.modulus = d) :
    budget R d i j + 1 ≤ budget (r::R) d i j := by
  obtain ⟨t,hit⟩ := h.2
  have ai (dvd : 11 ∣ Stride.part 143 r.modulus) : r.residue % 11 = i := by
    have e := digit_of_hit hit (Nat.dvd_trans dvd (Nat.gcd_dvd_left _ _))
    unfold phase at e
    omega
  have aj (dvd : 13 ∣ Stride.part 143 r.modulus) : r.residue % 13 = j := by
    have e := digit_of_hit hit (Nat.dvd_trans dvd (Nat.gcd_dvd_left _ _))
    unfold phase at e
    omega
  have prod := Stride.factor 143 r.modulus
  rw [eq] at prod
  have part := Stride.part_dvd 143 r.modulus
  have pos := Nat.pos_of_dvd_of_pos part (by decide)
  unfold budget Uses
  rw [line_cons,line_cons,dot_cons,List.map_cons,List.count_cons]
  by_cases one : Stride.part 143 r.modulus = 1
  · rw [one,Nat.mul_one] at prod
    rw [if_pos (beq_iff_eq.mpr prod.symm)]
    omega
  rcases factors143 _ part (by omega) with k|k|k
  · rw [k] at prod
    rw [if_pos (And.intro prod.symm (ai (by rw [k];decide)))]
    omega
  · rw [k] at prod
    rw [if_pos (And.intro prod.symm (aj (by rw [k];decide)))]
    omega
  · rw [k] at prod
    have pt : point r = (i,j) := Prod.ext (ai (by rw [k];decide)) (aj (by rw [k];decide))
    rw [if_pos (And.intro prod.symm pt)]
    omega

noncomputable def suffixRows (R : List Row) (i j : Nat) :=
  Stride.restrictTo 143 R (phase i j)

theorem suffix_count (R : List Row) (d i j : Nat) (hi : i < 11) (hj : j < 13) :
    Uses d (suffixRows R i j) ≤ budget R d i j := by
  classical
  induction R with
  | nil => simp [Uses,suffixRows,Stride.restrictTo,Stride.active]
  | cons r R ih =>
    have easy := Nat.le_trans ih (budget_mono r R d i j)
    unfold Uses suffixRows Stride.restrictTo Stride.active at ih easy ⊢
    rw [List.filter_cons]
    split
    · next rd =>
      rw [List.map_cons,List.map_cons,List.count_cons]
      split
      · next eq =>
        exact Nat.le_trans (Nat.add_le_add_right ih 1)
          (matched r R d i j hi hj (of_decide_eq_true rd) (beq_iff_eq.mp eq))
      · exact easy
    exact easy
end OddCover.Anchor
