import Audit.Translation
import Audit.Exclusion
import Audit.WideEndpoints

/-! Kernel-only reductions for readers who want to examine the exact
finite obligations separately from the evaluation mechanism. Each
hypothesis below is an equality of closed Booleans. -/
namespace SignedCover
open OddCover

theorem seven_prime : OddPrime 7 :=
  (prime_iff 7).mpr ((Sieve.prime_iff 7).mp (by decide))

theorem seven_of_checks
    (h1 : Cuts.audit (Sieve.schedule Cuts.k7 20) = true)
    (h2 : Cuts.priceCheck = true)
    (h3 : Search.check Search.first = true)
    (h4 : Search.check Search.second = true)
    (h5 : Search.check Search.third = true)
    (h6 : Search.check Search.fourth = true) :
    tau 7 = 6 :=
  (exact_iff 7 6 seven_prime).mpr
    ⟨six_attained,Search.lower_of_checks (Cuts.audit_sound h1) h2 ⟨h3,h4,h5,h6⟩⟩

theorem uniform_of_check (h : Wide.check (Sieve.schedule 15 20) = true)
    (p : Nat) (hp : OddPrime p) : p - 4 ≤ tau p :=
  (lower_iff p _ hp).mpr (Wide.uniform_of_check h p ((prime_iff p).mp hp))

end SignedCover
