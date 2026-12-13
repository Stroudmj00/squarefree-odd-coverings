import Audit.Upper
import Audit.Uniform
import Audit.Exclusion
import Audit.PriceEvaluation
import Audit.SearchFirst
import Audit.SearchSecond
import Audit.SearchThird
import Audit.SearchFourth

/-! The four headline claims. The definitions are in Statement.lean.
See the audit for the exact list of finite native computations. -/
namespace OddCover

theorem grid_checks : Search.GridChecks :=
  ⟨Search.checkedFirst,Search.checkedSecond,Search.checkedThird,Search.checkedFourth⟩

theorem no_five_or_fewer {C : List Row} (valid : Allowed 7 C) (cover : Covers C)
    (few : Uses 7 C ≤ 5) : False :=
  Search.exclude_five Cuts.books grid_checks valid cover few

theorem seven_lower : LowerBound 7 6 := by
  intro C valid cover
  by_cases few : Uses 7 C ≤ 5
  · exact (no_five_or_fewer valid cover few).elim
  omega

theorem tau_seven : Exact 7 6 := ⟨six_attained,seven_lower⟩

theorem headline : Attained 7 6 ∧ LowerBound 7 6 ∧ Exact 7 6 ∧ UniformClaim :=
  ⟨six_attained,seven_lower,tau_seven,uniform_lower⟩

end OddCover
