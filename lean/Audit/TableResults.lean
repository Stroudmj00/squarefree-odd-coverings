import Audit.Main
import Audit.Five
import Audit.SmallEvaluation

/-! All the lower bounds in the proposed theorem of the paper. -/
namespace OddCover

theorem five_lower : LowerBound 5 4 := by
  obtain ⟨s,h⟩ := Wide.checked_schedule (k := 15) (w := 5) (t := Wide.threshold) Wide.checked
  exact Five.lower s h

theorem eleven_lower : LowerBound 11 9 :=
  Wide.small_of_check Wide.smallEvaluated 11 (by decide)

theorem thirteen_to_twenty_three (p : Nat) (hp : IsOddPrime p)
    (lo : 13 ≤ p) (hi : p ≤ 23) : LowerBound p (p-3) := by
  have test : ((List.range 24).all fun q => decide
      (13 ≤ q → Sieve.prime q = true → q ∈ Wide.exceptions)) = true := by decide +kernel
  have mem := of_decide_eq_true (List.all_eq_true.mp test p (List.mem_range.mpr (by omega)))
    lo ((Sieve.prime_iff p).mpr hp)
  have h := Wide.small_of_check Wide.smallEvaluated p mem
  have eq : p+1-Wide.remaining p = p-3 := by unfold Wide.remaining;rw [if_neg (by omega)];omega
  rwa [eq] at h

theorem paper_bounds : LowerBound 5 4 ∧ Exact 7 6 ∧ LowerBound 11 9 ∧
    (∀ p, IsOddPrime p → 13 ≤ p → p ≤ 23 → LowerBound p (p-3)) ∧ UniformClaim :=
  ⟨five_lower,tau_seven,eleven_lower,thirteen_to_twenty_three,uniform_lower⟩

end OddCover
