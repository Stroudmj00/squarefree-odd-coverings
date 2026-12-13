import Audit.SmallPrimes

/-! Check the five additional prime schedules used for the stronger
entries in the paper's table. -/
namespace OddCover.Wide

theorem smallEvaluated : smallCheck = true := by native_decide

#print axioms OddCover.Wide.smallEvaluated
end OddCover.Wide
