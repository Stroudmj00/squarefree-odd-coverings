import Audit.Implications
import Audit.TableResults

/-! The conclusions expressed using a literal minimum over systems of
congruences with arbitrary signed residues. See Signed.lean for definitions. -/
namespace SignedCover

theorem no_five_or_fewer (C : System) (v : Valid 7 C) (h : Covers C)
    (few : multiplicity 7 C ≤ 5) : False := by
  obtain ⟨D,vd,hd,count⟩ := (realized_iff 7 _).mp ⟨C,v,h,rfl⟩
  exact OddCover.no_five_or_fewer vd hd (count ▸ few)

theorem tau_seven : tau 7 = 6 :=
  (exact_iff 7 6 seven_prime).mpr OddCover.tau_seven

theorem uniform_lower (p : Nat) (hp : OddPrime p) : p - 4 ≤ tau p :=
  (lower_iff p (p - 4) hp).mpr (OddCover.uniform_lower p ((prime_iff p).mp hp))

/-- This form also avoids truncated subtraction at p = 3. -/
theorem uniform_add (p : Nat) (hp : OddPrime p) : p ≤ tau p + 4 := by
  have := uniform_lower p hp
  omega

theorem headline :
    Realized 7 6 ∧
    (∀ C, Valid 7 C → Covers C → multiplicity 7 C ≤ 5 → False) ∧
    tau 7 = 6 ∧ (∀ p, OddPrime p → p - 4 ≤ tau p) :=
  ⟨six_suffice,no_five_or_fewer,tau_seven,uniform_lower⟩

theorem paper_bounds :
    4 ≤ tau 5 ∧ tau 7 = 6 ∧ 9 ≤ tau 11 ∧
    (∀ p, OddPrime p → 13 ≤ p → p ≤ 23 → p - 3 ≤ tau p) ∧
    (∀ p, OddPrime p → p - 4 ≤ tau p) := by
  have h5 := (prime_iff 5).mpr ((OddCover.Sieve.prime_iff 5).mp (by decide))
  have h11 := (prime_iff 11).mpr ((OddCover.Sieve.prime_iff 11).mp (by decide))
  refine ⟨(lower_iff 5 4 h5).mpr OddCover.five_lower, tau_seven,
    (lower_iff 11 9 h11).mpr OddCover.eleven_lower,?_,uniform_lower⟩
  intro p hp lo hi
  exact (lower_iff p _ hp).mpr (OddCover.thirteen_to_twenty_three p ((prime_iff p).mp hp) lo hi)

end SignedCover
