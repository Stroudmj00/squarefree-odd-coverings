import Std

/-!
Finite, rational version of the path argument in II.3.
A full path repeatedly raises one coordinate. Its clipped version stops
raising a coordinate once the target value has been reached. Prices are
always measured on the full path, even when the clipped path skips a move.
-/
namespace OddCover.Path
variable {ι : Type} [DecidableEq ι]

def Below (x y : ι → Nat) : Prop := ∀ i, x i ≤ y i

def bump (x : ι → Nat) (i : ι) : ι → Nat :=
  fun j => if j = i then x j + 1 else x j

def clip (x t : ι → Nat) : ι → Nat := fun i => min (x i) (t i)

def Inc (F : (ι → Nat) → Rat) (x : ι → Nat) (i : ι) : Rat :=
  F (bump x i) - F x

def IncreasingDifferences (F : (ι → Nat) → Rat) : Prop :=
  ∀ x y, Below x y → ∀ i, Inc F x i ≤ Inc F y i

def run (x : ι → Nat) : List ι → (ι → Nat)
  | [] => x
  | i :: rest => run (bump x i) rest

def charge (F : (ι → Nat) → Rat) (t x : ι → Nat) : List ι → Rat
  | [] => 0
  | i :: rest => (if x i < t i then Inc F x i else 0) + charge F t (bump x i) rest

theorem clip_step (x t : ι → Nat) (i : ι) :
    clip (bump x i) t =
      if x i < t i then bump (clip x t) i else clip x t := by
  funext j
  by_cases h : x i < t i <;> by_cases m : j = i <;>
    simp [h, m, clip, bump] <;> omega

theorem clipped_bound (F : (ι → Nat) → Rat) (idiff : IncreasingDifferences F)
    (t x : ι → Nat) (moves : List ι) :
    F (clip (run x moves) t) ≤ F (clip x t) + charge F t x moves := by
  induction moves generalizing x with
  | nil => simp [run, charge] <;> grind only
  | cons i rest ih =>
    have h := ih (bump x i)
    rw [clip_step] at h
    rw [run, charge]
    have less : Below (clip x t) x := fun j => Nat.min_le_left _ _
    have diff := idiff _ _ less i
    by_cases take : x i < t i
    · rw [if_pos take] at h ⊢
      unfold Inc at diff ⊢
      grind only
    · rw [if_neg take] at h ⊢
      grind only

/-- The reference path is allowed to extend beyond the target in each
    coordinate. The bound uses the same path for every target. -/
theorem path_bound (F : (ι → Nat) → Rat) (idiff : IncreasingDifferences F)
    (t x : ι → Nat) (moves : List ι)
    (start : Below x t) (finish : Below t (run x moves)) :
    F t ≤ F x + charge F t x moves := by
  have first : clip x t = x := funext (fun i => Nat.min_eq_left (start i))
  have last : clip (run x moves) t = t := funext (fun i => Nat.min_eq_right (finish i))
  have h := clipped_bound F idiff t x moves
  rw [first, last] at h
  exact h

theorem path_total (F : (ι → Nat) → Rat) (x : ι → Nat) (moves : List ι) :
    F (run x moves) = F x + charge F (run x moves) x moves := by
  have grow (y : ι → Nat) (xs : List ι) : Below y (run y xs) := by
    induction xs generalizing y with
    | nil => exact fun _ => Nat.le_refl _
    | cons i rest ih =>
      intro j
      exact Nat.le_trans (show y j ≤ bump y i j by unfold bump; split <;> omega)
        (ih (bump y i) j)
  induction moves generalizing x with
  | nil => simp [run, charge] <;> grind only
  | cons i rest ih =>
    have gt := grow (bump x i) rest i
    have take : x i < run (bump x i) rest i := by simpa [bump, Nat.lt_iff_add_one_le] using gt
    rw [run, charge, if_pos take]
    have h := ih (bump x i)
    unfold Inc
    grind only

#print axioms OddCover.Path.path_bound
end OddCover.Path
