import Audit.WideMasks

/-! Sums of incidences on 2 × 4 × w grids for w = 3, 4 or 5. -/
namespace OddCover.Wide
open OddCover.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def mass (S : List Cell) (f : Cell → Nat) := (S.map f).sum

theorem mono {S : List Cell} {f g : Cell → Nat} (h : ∀ x ∈ S, f x ≤ g x) :
    mass S f ≤ mass S g := by
  unfold mass
  induction S with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem shrink {S L : List Cell} (h : S.Sublist L) (f : Cell → Nat) :
    mass S f ≤ mass L f := by
  unfold mass
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih => simp only [List.map_cons,List.sum_cons];omega
  | cons₂ a h ih => simp only [List.map_cons,List.sum_cons];omega

theorem plus (S : List Cell) (f g : Cell → Nat) :
    mass S (fun x => f x + g x) = mass S f + mass S g := by
  unfold mass
  induction S with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons];omega

theorem const_one (S : List Cell) : mass S (fun _ => 1) = S.length := by
  unfold mass
  induction S with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons];omega

theorem live_sub (w a b c : Nat) (u : Cell) :
    (live w a b c u).Sublist (Wide.box w) :=
  List.Sublist.trans List.erase_sublist List.filter_sublist

def testSingle (w : Nat) (H : List Cell) (y : Cell) :=
  decide (mass H (R y) ≤ (if H.length = 7*w-6 then 6*w+5-min w 4 else 6*w+5) ∧
    mass H (fun x => R y x - 1) ≤ (if H.length = 7*w-6 then w+4 else w+5) ∧
    mass H (fun x => R y x - 2) ≤ 1)

def singles (w : Nat) : Bool :=
  (List.range 2).all fun a => (List.range 2).all fun b => (List.range 2).all fun c =>
    let H := openCells w a b c
    decide (7*w-6 ≤ H.length) && (Wide.box w).all (testSingle w H)

theorem singles_checked {w : Nat} (hw : Width w) : singles w = true := by
  rcases hw with rfl|rfl|rfl <;> decide +kernel

theorem single_mass {w a b c : Nat} (hw : Width w) (ha : a < 2) (hb : b < 2)
    (hc : c < 2) (u : Cell) {y : Cell} (hy : y ∈ Wide.box w) :
    let S := live w a b c u
    7*w-7 ≤ S.length ∧ mass S (R y) ≤ (if S.length = 7*w-7 then 6*w+5-min w 4 else 6*w+5) ∧
      mass S (fun x => R y x - 1) ≤ (if S.length = 7*w-7 then w+4 else w+5) ∧
      mass S (fun x => R y x - 2) ≤ 1 := by
  have width : 3 ≤ w := by unfold Width at hw;omega
  have f := List.all_eq_true.mp (singles_checked hw) a (List.mem_range.mpr ha)
  have g := List.all_eq_true.mp f b (List.mem_range.mpr hb)
  have h := List.all_eq_true.mp g c (List.mem_range.mpr hc)
  have ⟨len0,all⟩ := Bool.and_eq_true_iff.mp h
  have len := of_decide_eq_true len0
  have ⟨i,j,k⟩ := of_decide_eq_true (List.all_eq_true.mp all y hy)
  have sub : (live w a b c u).Sublist (openCells w a b c) := List.erase_sublist
  have r := Nat.le_trans (shrink sub _) i
  have s := Nat.le_trans (shrink sub _) j
  have l : (live w a b c u).length = if u ∈ openCells w a b c then
      (openCells w a b c).length - 1 else (openCells w a b c).length := List.length_erase
  refine ⟨?_,?_,?_,Nat.le_trans (shrink sub _) k⟩ <;> dsimp only <;> split at l <;>
    (try split at r <;> split at s) <;> (try split) <;> omega

end OddCover.Wide
