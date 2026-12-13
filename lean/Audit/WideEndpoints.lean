import Audit.WideCompare
import Audit.Sieve

/-! A single full schedule through 2^20. The grid used in this proof
requires only four powers of two and their doubling partners. -/
namespace OddCover.Wide
open OddCover.Intervals OddCover.Recursion

def threshold (p : Nat) :=
  if p > 20000 then (p-1)/3 else
  if 15193 ≤ p then 8192 else if 7547 ≤ p then 4096 else if 3761 ≤ p then 2048 else
  if 1901 ≤ p then 1024 else if 977 ≤ p then 512 else if 503 ≤ p then 256 else
  if 263 ≤ p then 128 else if 137 ≤ p then 64 else if 71 ≤ p then 32 else
  if 41 ≤ p then 16 else if 23 ≤ p then 8 else if 11 ≤ p then 4 else 2

def mesh := (List.range 21).map fun i => 2^i
def scale : Int := (5000000000 : Int) * (Signs.unit : Int)
def tests : List Nat := [1,2,4,8]

def below (w : Nat) (z : Table) : Bool :=
  tests.all fun n => decide ((readBox z n).hi ≤ (5000000000 : Int)*(limit w n : Int))

def checkAt (w : Nat) (t : Nat → Nat) (ps : List Nat) : Bool :=
  (ps.all fun p => decide (t p < p)) && below w (runTable mesh 20 scale t ps)

def check := checkAt 5 threshold

theorem mesh_closed : Closed mesh (2^20) := by
  have h : (mesh.all fun x => decide (x < 2^20 → x+x ∈ mesh)) = true := by decide +kernel
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem below_sound {k w : Nat} {t : Nat → Nat} {ps : List Nat} (s : Schedule k 20 ps t)
    (b : below w (runTable mesh 20 scale t ps) = true) :
    Fits w (diagonal 20 t ps) := by
  intro n hn
  have mem : n ∈ mesh := by rcases hn with rfl|rfl|rfl|rfl <;> decide +kernel
  have sub : n ∈ tests := by simpa [tests] using hn
  have cap := of_decide_eq_true (List.all_eq_true.mp b n sub)
  have v := (diagonal_box s mesh_closed (s := scale) (by decide) mem).2
  have h := Rat.le_trans v (Rat.intCast_le_intCast.mpr cap)
  unfold scale at h
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,
      Rat.mul_assoc] at h
  exact Rat.le_of_mul_le_mul_left h (Rat.intCast_pos.mpr (by decide))

theorem checked_schedule {k w : Nat} {t : Nat → Nat}
    (h : checkAt w t (Sieve.schedule k 20) = true) :
    Schedule k 20 (Sieve.schedule k 20) t ∧ Fits w (diagonal 20 t (Sieve.schedule k 20)) := by
  obtain ⟨valid,below⟩ := Bool.and_eq_true_iff.mp h
  have s := Sieve.sound (k := k) (j := 20) (by decide) t
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp valid p hp))
  exact ⟨s,below_sound s below⟩

/-- The entire computational obligation for the uniform lower bound is
one equality of closed booleans. -/
theorem uniform_of_check (h : check (Sieve.schedule 15 20) = true) : UniformClaim := by
  obtain ⟨s,fit⟩ := checked_schedule (k := 15) (w := 5) (t := threshold) h
  exact uniform_of_fits s fit

#print axioms OddCover.Wide.uniform_of_check
end OddCover.Wide
