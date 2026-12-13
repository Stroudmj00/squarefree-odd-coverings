import Audit.Blend

/-! Close the induction in (I.2) by combining the fixed-count comparison
with finite differences in the pure multiplicity. -/
namespace OddCover.Recursion
open OddCover.PrimeStep OddCover.Slope
set_option maxHeartbeats 600000

variable {p t : Nat} {F G : Counts → Rat}

def add (a b : Counts) : Counts := fun j => a j + b j

structure LinearMap (L : Counts → Counts) : Prop where
  mono : ∀ a b, (∀ j, a j ≤ b j) → ∀ j, L a j ≤ L b j
  sum : ∀ a d, L (add a d) = add (L a) (L d)

theorem linear_without (p : Nat) : LinearMap (without p) := by
  constructor
  · intro a b le j
    unfold without
    split
    · exact Nat.le_refl _
    exact le j
  intro a d
  funext j
  dsimp only [without,add]
  split <;> omega

theorem linear_with (p : Nat) : LinearMap (withPrime p) := by
  constructor
  · intro a b le j
    unfold withPrime
    split
    · exact Nat.le_refl _
    exact le _
  intro a d
  funext j
  dsimp only [withPrime,add]
  split <;> omega

theorem linear_sum {L K : Counts → Counts} (a : LinearMap L) (b : LinearMap K) :
    LinearMap (fun n => add (L n) (K n)) := by
  constructor
  · intro u v le j
    exact Nat.add_le_add (a.mono _ _ le j) (b.mono _ _ le j)
  intro u v
  dsimp only
  rw [a.sum,b.sum]
  funext j
  dsimp only [add]
  omega

theorem pullback {L : Counts → Counts} (h : LinearMap L) (f : Shape F) :
    Shape (fun n => F (L n)) := by
  constructor
  · intro a b le
    exact f.mono _ _ (h.mono a b le)
  intro a b d le
  change F (L (add a d)) - F (L a) ≤ F (L (add b d)) - F (L b)
  rw [h.sum,h.sum]
  exact f.inc _ _ (L d) (h.mono _ _ le)

theorem inc_gain {L K : Counts → Counts} (a : LinearMap L) (b : LinearMap K) (hf : Shape F) :
    MonotoneCost (fun n => F (add (L n) (K n)) - F (L n)) := by
  intro x y le
  have first := hf.inc _ _ (K x) (a.mono _ _ le)
  have second := hf.mono (add (L y) (K x)) (add (L y) (K y))
    (fun j => Nat.add_le_add_left (b.mono x y le j) _)
  refine Rat.le_trans first ?_
  change F (add (L y) (K x)) - F (L y) ≤ F (add (L y) (K y)) - F (L y)
  grind only

theorem combine_shape (ht : t < p) (hf : Shape F) (hg : Shape G)
    (order : ∀ a, F a ≤ G a) (diff : MonotoneCost (fun n => G n - F n)) :
    Shape (fun n => atCount p t (n p) F G n) := by
  have pos (n : Counts) := (Rat.le_iff_sub_nonneg _ _).mp (order n)
  have fixed (x : Nat) := fixed_shape ht x hf hg diff
  have cross (a b : Counts) (le : ∀ j, a j ≤ b j) (x y : Nat) (xy : x ≤ y) (k : Nat) :
      atCount p t (x+k) F G a - atCount p t x F G a ≤
        atCount p t (y+k) F G b - atCount p t y F G b :=
    inc_x ht xy k _ _ (pos a) (diff a b le)
  constructor
  · intro a b le
    exact Rat.le_trans ((fixed (a p)).mono a b le) (step_mono_x ht (le p) _ (pos b))
  intro a b d le
  have a1 := (fixed (a p)).inc a b d le
  change atCount p t (a p) F G (add a d) - atCount p t (a p) F G a ≤
    atCount p t (a p) F G (add b d) - atCount p t (a p) F G b at a1
  have a2 := cross b (add b d) (fun j => Nat.le_add_right _ _) (a p) (a p)
    (Nat.le_refl _) (b p - a p)
  rw [Nat.add_sub_of_le (le p)] at a2
  have a3 := cross (add a d) (add b d) (fun j => Nat.add_le_add_right (le j) _)
    (a p) (b p) (le p) (d p)
  change atCount p t (a p+d p) F G (add a d) - atCount p t (a p) F G a ≤
    atCount p t (b p+d p) F G (add b d) - atCount p t (b p) F G b
  grind only

theorem prepend_shape (ht : t < p) (hf : Shape F) :
    Shape (prepend p t F) := by
  have a := linear_without p
  have b := linear_with p
  exact combine_shape ht (pullback a hf) (pullback (linear_sum a b) hf)
    (fun n => hf.mono _ _ (fun j => Nat.le_add_right _ _)) (inc_gain a b hf)

theorem step_pos (ht : t < p) (x : Nat) {u d : Rat} (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ step p t x u d := by
  unfold step
  have tp := Rat.natCast_lt_natCast.mpr ht
  split
  · next h =>
    have ip := Rat.inv_pos.mpr (show (0 : Rat) < (p : Rat)-x by grind)
    have a := Rat.mul_nonneg hd (Rat.le_of_lt ip)
    rw [Rat.max_def,Rat.div_def]
    split <;> grind
  · next h =>
    have ip := Rat.inv_pos.mpr (show (0 : Rat) < (p : Rat)-t by grind)
    have a := Rat.mul_nonneg (show 0 ≤ d+(x : Rat)-t by grind) (Rat.le_of_lt ip)
    rw [Rat.div_def]
    grind only

structure Law (k : Nat) (F : Counts → Rat) : Prop extends Shape F where
  pos : ∀ n, 0 ≤ F n
  necessary : Necessary k F

theorem prepend_law {k : Nat} (hp : IsOddPrime p) (ht : t < p)
    (base : Law (k*p) F) : Law k (prepend p t F) := by
  refine ⟨prepend_shape ht base.toShape,?_,
    prepend_necessary hp _ (Rat.natCast_lt_natCast.mpr ht) F base.pos base.mono base.inc base.necessary⟩
  intro n
  exact step_pos ht _ (base.pos _) ((Rat.le_iff_sub_nonneg _ _).mp
    (base.mono _ _ (fun j => Nat.le_add_right _ _)))

#print axioms OddCover.Recursion.prepend_law
end OddCover.Recursion
