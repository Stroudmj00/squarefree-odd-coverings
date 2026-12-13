import Audit.Table

/-! Regression tests. The short lists exercise both branches and
off-power arguments. Neither list is the prime schedule for the paper. -/
namespace OddCover.Intervals.Tests
open OddCover.Recursion
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

def mesh : List Nat := [1,2,3,4,6,8,12]
def primes : List Nat := [3,5,7]
def threshold (p : Nat) := p/2+1
def trial := runTable mesh 3 1000000 threshold primes

theorem short_enclosure :
    Encloses 1000000 156041664 156041671 (diagonal 3 threshold primes 3) := by
  have closed : Closed mesh (2^3) := by
    have h : (mesh.all fun x => decide (x < 2^3 → x+x ∈ mesh)) = true := by decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
  have valid (p : Nat) (hp : p ∈ primes) : threshold p < p ∧ p ≤ 2^3 := by
    simp [primes] at hp
    rcases hp with e|e|e <;> subst p <;> decide
  have a : (readBox trial 3).lo = 156041664 ∧ (readBox trial 3).hi = 156041671 := by
    decide +kernel
  have h : (readBox trial 3).holds 1000000 (diagonal 3 threshold primes 3) :=
    (table_sound mesh 3 1000000 threshold primes closed (by decide) valid).2 3 (by decide)
  unfold Box.holds at h
  rwa [a.1,a.2] at h

theorem high_sample : (readBox trial 12).lo = 9751166642 ∧ (readBox trial 12).hi = 9751166691 :=
  by decide +kernel

/-- Removing the doubling partner 6 must make point 3 invalid. -/
theorem missing_partner : ¬ Closed [1,2,3,4,8,12] (2^3) := by
  intro closed
  have bad := closed 3 (by decide) (by decide)
  exact (by decide : 3+3 ∉ [1,2,3,4,8,12]) bad

#print axioms OddCover.Intervals.Tests.short_enclosure
end OddCover.Intervals.Tests
