import Audit.Fees

/-! The finite independent prices of (II.2) hold for all relevant
coverings simultaneously. H can be arbitrarily large and the fees
are defined at all arguments, including zero. -/
namespace OddCover.Fees
open OddCover.Recursion OddCover.Stride

structure ConvexPrice (f : Nat → Rat) : Prop where
  zero : f 0 = 0
  base : f 1 = 0
  mono : ∀ a b, a ≤ b → f a ≤ f b
  inc : ∀ a b, a ≤ b → f (a+1)-f a ≤ f (b+1)-f b

structure Prices (V : Nat → Rat) (k B H : Nat) (f : Nat → Nat → Rat) : Prop where
  convex : ∀ d, ConvexPrice (f d)
  total : ∀ a, 1 ≤ a → sumTo (fun d => f d a) H = V a - V 1
  cover : ∀ R, TailRows k R → (∀ r ∈ R, r.modulus ≤ B) → Covers R →
    1 ≤ V 1 + sumTo (fun d => f d (Uses d R)) H

theorem independent {k j : Nat} {ps : List Nat} {t : Nat → Nat}
    (s : Schedule k j ps t) (B : Nat) :
    ∃ H, B < H ∧ ∃ f, Prices (diagonal j t ps) k B H f := by
  obtain ⟨H,big,F,hf,_,flat,law⟩ := cost_on_labels s B
  have all (a : Nat) : F (fun _ => a) = diagonal j t ps a :=
    flat _ _ (fun _ _ => rfl)
  have last (a : Nat) : F (stage a H) = diagonal j t ps (a+1) :=
    flat _ _ (fun d h => by rw [stage,if_pos h])
  refine ⟨H,big,fee F,fun d =>
    ⟨rfl,fee_base F d,fee_mono hf d,fee_convex hf d⟩,fee_total F _ H all last,?_⟩
  intro R rows bound cov
  have cap (i : Nat) : counts R i ≤ R.length + 1 := by
    have h := List.count_le_length (l := R.map Row.modulus) (a := i)
    rw [List.length_map] at h
    exact Nat.le_trans h (Nat.le_succ _)
  have small (i : Nat) (hi : H ≤ i) : counts R i ≤ 1 := by
    have absent : i ∉ R.map Row.modulus := by
      intro mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      have := bound r hr
      omega
    unfold counts Uses
    rw [List.count_eq_zero_of_not_mem absent]
    decide
  have h := bill_upper hf (counts R) H small (R.length+1) (by omega) cap
  rw [all] at h
  exact Rat.le_trans (law _ rows bound cov) h

theorem sum_add (f g : Nat → Rat) (H : Nat) :
    sumTo (fun i => f i + g i) H = sumTo f H + sumTo g H := by
  induction H with
  | zero => simp only [sumTo];grind only
  | succ i ih => rw [sumTo,sumTo ,sumTo,ih];grind only

theorem sum_mono (f g : Nat → Rat) (H : Nat) (le : ∀ i, i < H → f i ≤ g i) :
    sumTo f H ≤ sumTo g H := by
  induction H with
  | zero => exact Rat.le_refl
  | succ i ih =>
    have a := ih (fun j h => le j (by omega))
    have b := le i (by omega)
    rw [sumTo,sumTo]
    grind only

theorem diagonal_midpoint {k j : Nat} {ps : List Nat} {t : Nat → Nat}
    (s : Schedule k j ps t) (a : Nat) (ha : 1 ≤ a) :
    2 * diagonal j t ps (a+1) ≤ diagonal j t ps a + diagonal j t ps (a+2) := by
  obtain ⟨H,_,f,price⟩ := independent s 0
  have m := sum_mono (fun d => f d (a+1) + f d (a+1))
    (fun d => f d a + f d (a+2)) H (fun d _ => by
      have h := (price.convex d).inc a (a+1) (by omega)
      change f d (a+1) - f d a ≤ f d (a+2)-f d (a+1) at h
      grind only)
  rw [sum_add (fun d => f d (a+1)) (fun d => f d (a+1)),
    sum_add (fun d => f d a) (fun d => f d (a+2)),price.total _ ha,
    price.total (a+1) (by omega),price.total (a+2) (by omega)] at m
  grind only

#print axioms OddCover.Fees.independent
#print axioms OddCover.Fees.diagonal_midpoint
end OddCover.Fees
