import Audit.CertifiedBook
import Audit.CutEvaluation

/-! Evaluation of the five finite transfer and rounding checks. -/
namespace OddCover.Cuts

theorem priceEvaluated : priceCheck = true := by native_decide
theorem books : Books := books_sound tables priceEvaluated

#print axioms OddCover.Cuts.books
end OddCover.Cuts
