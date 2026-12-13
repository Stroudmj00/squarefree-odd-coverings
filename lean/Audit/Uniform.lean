import Audit.WideEndpoints

/-! The uniform theorem. The single large closed evaluation in this
module uses Lean's native_decide. The reduction, including the sieve
proof and the rounding analysis, lives in kernel-only modules. -/
namespace OddCover

theorem Wide.checked : Wide.check (Sieve.schedule 15 20) = true := by
  native_decide

theorem uniform_lower : UniformClaim := Wide.uniform_of_check Wide.checked

theorem all_odd_primes (p : Nat) (hp : IsOddPrime p) (C : List Row)
    (valid : Allowed p C) (covers : Covers C) : p - 4 ≤ Uses p C :=
  uniform_lower p hp C valid covers

#print axioms OddCover.uniform_lower
#print axioms OddCover.all_odd_primes
end OddCover
