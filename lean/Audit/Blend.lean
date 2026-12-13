import Audit.Slope
import Audit.Prepend

/-! At fixed pure count, the two competitors are affine combinations.
The difference between competitors is monotone. This extra condition
is essential when taking a maximum. -/
namespace OddCover.Recursion
open OddCover.PrimeStep OddCover.Slope
set_option maxHeartbeats 600000

structure Shape (F : Counts → Rat) : Prop where
  mono : MonotoneCost F
  inc : IncreasingDifferences F

def blend (r c : Rat) (F G : Counts → Rat) (n : Counts) :=
  (1-r)*F n + r*G n + c

variable {F G : Counts → Rat} {r s : Rat}

theorem blend_shape (hf : Shape F) (hg : Shape G) (lo : 0 ≤ r) (hi : r ≤ 1) (c : Rat) :
    Shape (blend r c F G) := by
  constructor
  · intro a b le
    have x := Rat.mul_le_mul_of_nonneg_left (hf.mono a b le) (show 0 ≤ 1-r by grind)
    have y := Rat.mul_le_mul_of_nonneg_left (hg.mono a b le) lo
    unfold blend
    grind only
  · intro a b d le
    have eq (u : Counts) : gain (blend r c F G) u d =
        (1-r)*gain F u d + r*gain G u d := by unfold gain blend; grind only
    rw [eq,eq]
    have x := Rat.mul_le_mul_of_nonneg_left (hf.inc a b d le) (show 0 ≤ 1-r by grind)
    have y := Rat.mul_le_mul_of_nonneg_left (hg.inc a b d le) lo
    grind only

theorem blend_order (diff : MonotoneCost (fun n => G n - F n)) (rs : r ≤ s) (c e : Rat) :
    MonotoneCost (fun n => blend s e F G n - blend r c F G n) := by
  intro a b le
  have eq (n : Counts) :
      blend s e F G n - blend r c F G n = (s-r)*(G n-F n) + (e-c) := by
    unfold blend; grind only
  dsimp only
  rw [eq,eq]
  have := Rat.mul_le_mul_of_nonneg_left (diff a b le) (show 0 ≤ s-r by grind)
  grind only

theorem max_four (a b c d A B C D : Rat)
    (f : b-a ≤ d-c) (g : B-A ≤ D-C) (two : B-b ≤ D-d) (three : C-c ≤ D-d) :
    max b B - max a A ≤ max d D - max c C := by
  simp only [Rat.max_def]
  split <;> split <;> split <;> split <;> grind only

theorem max_shape (hf : Shape F) (hg : Shape G) (diff : MonotoneCost (fun n => G n - F n)) :
    Shape (fun n => max (F n) (G n)) := by
  constructor
  · intro a b le
    have := hf.mono a b le
    have := hg.mono a b le
    simp only [Rat.max_def]
    split <;> split <;> grind only
  intro a b d le
  exact max_four _ _ _ _ _ _ _ _ (hf.inc a b d le) (hg.inc a b d le)
    (diff (fun j => a j + d j) (fun j => b j + d j)
      (fun j => Nat.add_le_add_right (le j) _))
    (diff b (fun j => b j + d j) (fun _ => Nat.le_add_right _ _))

def atCount (p t x : Nat) (F G : Counts → Rat) (n : Counts) : Rat :=
  step p t x (F n) (G n-F n)

theorem gap_one {p t : Nat} (ht : t < p) : (1 : Rat) ≤ (p : Rat) - t := by
  have h := Rat.natCast_le_natCast.mpr (show t+1 ≤ p by omega)
  rw [Rat.natCast_add] at h
  change (t : Rat) + 1 ≤ (p : Rat) at h
  grind only

theorem fixed_shape {p t : Nat} (ht : t < p) (x : Nat)
    (hf : Shape F) (hg : Shape G) (diff : MonotoneCost (fun n => G n - F n)) :
    Shape (atCount p t x F G) := by
  have h := gap_one ht
  have pos : 0 ≤ ((p : Rat)-t)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
  have hi := inv_unit h
  by_cases low : x < t
  · have lt := Rat.natCast_lt_natCast.mpr low
    have g := gap_one (show x < p by omega)
    have pos' : 0 ≤ ((p : Rat)-x)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
    have le := inv_anti (show (0 : Rat) < (p : Rat)-t by grind)
      (show (p : Rat)-t ≤ (p : Rat)-x by grind)
    have eq : atCount p t x F G = fun n =>
        max (blend ((p : Rat)-x)⁻¹ 0 F G n)
          (blend ((p : Rat)-t)⁻¹ (-(((t : Rat)-x)/((p : Rat)-x))) F G n) := by
      funext n
      unfold atCount step blend
      rw [if_pos lt]
      simp only [Rat.div_def,Rat.max_def]
      split <;> split <;> grind
    rw [eq]
    exact max_shape (blend_shape hf hg pos' (inv_unit g) _)
      (blend_shape hf hg pos hi _) (blend_order diff le _ _)
  have lt := Rat.natCast_le_natCast.mpr (show t ≤ x by omega)
  have eq : atCount p t x F G =
      blend ((p : Rat)-t)⁻¹ (((x : Rat)-t)/((p : Rat)-t)) F G := by
    funext n
    unfold atCount step blend
    rw [if_neg (by grind),Rat.div_def,Rat.div_def]
    grind only
  rw [eq]
  exact blend_shape hf hg pos hi _

end OddCover.Recursion
