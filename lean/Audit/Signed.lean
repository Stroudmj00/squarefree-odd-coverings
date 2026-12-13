import Std

/-! A second statement of the problem, independent of the implementation.
A pair (m,a) stands for n ≡ a (mod m). Residues may be arbitrary integers.
Only exact equality to p counts towards its multiplicity. -/
namespace SignedCover

abbrev System := List (Nat × Int)

def multiplicity (p : Nat) (C : System) : Nat :=
  (C.filter fun r => r.1 == p).length

def Valid (p : Nat) (C : System) : Prop :=
  (∀ r ∈ C, (∃ k : Nat, 0 < k ∧ r.1 = 2*k + 1) ∧
    ∀ d : Nat, d^2 ∣ r.1 → d ≤ 1) ∧
  (∀ m : Nat, m ≠ p → multiplicity m C ≤ 1)

def Covers (C : System) : Prop :=
  ∀ n : Int, ∃ r ∈ C, n % (r.1 : Int) = r.2 % (r.1 : Int)

def OddPrime (p : Nat) : Prop :=
  1 < p ∧ p % 2 = 1 ∧ ∀ a b : Nat, a*b = p → a = 1 ∨ b = 1

def Realized (p k : Nat) : Prop :=
  ∃ C : System, Valid p C ∧ Covers C ∧ multiplicity p C = k

def Minimum (p k : Nat) : Prop :=
  Realized p k ∧ ∀ j, Realized p j → k ≤ j

/-- The fallback value is unreachable for odd primes, as proved by tau_spec. -/
noncomputable def tau (p : Nat) : Nat := by
  classical
  exact if h : ∃ k, Minimum p k then Classical.choose h else 0

end SignedCover
