import Std

/-! Direct statement of the squarefree question. Lists retain multiplicity. -/
namespace OddCover

structure Row where
  modulus : Nat
  residue : Nat
  deriving DecidableEq, Repr

def Hits (n : Int) (r : Row) : Prop :=
  (r.modulus : Int) ∣ (n - (r.residue : Int))

def Covers (C : List Row) : Prop := ∀ n : Int, ∃ r ∈ C, Hits n r

def Squarefree (m : Nat) : Prop :=
  ∀ d : Nat, 2 ≤ d → ¬ (d * d ∣ m)

def Uses (p : Nat) (C : List Row) : Nat := (C.map Row.modulus).count p

def Allowed (p : Nat) (C : List Row) : Prop :=
  (∀ r ∈ C, 1 < r.modulus ∧ r.modulus % 2 = 1 ∧ Squarefree r.modulus) ∧
  ((C.map Row.modulus).filter (fun m => m != p)).Nodup

def Attained (p k : Nat) : Prop :=
  ∃ C : List Row, Allowed p C ∧ Covers C ∧ Uses p C = k

def LowerBound (p k : Nat) : Prop :=
  ∀ C : List Row, Allowed p C → Covers C → k ≤ Uses p C

def Exact (p k : Nat) : Prop := Attained p k ∧ LowerBound p k

def IsOddPrime (p : Nat) : Prop :=
  1 < p ∧ p % 2 = 1 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def UniformClaim : Prop :=
  ∀ p : Nat, IsOddPrime p → LowerBound p (p - 4)

end OddCover
