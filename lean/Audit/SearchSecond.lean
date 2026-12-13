import Audit.Search

/-! Full finite evaluation for the second canonical grid. -/
namespace OddCover.Search

theorem checkedSecond : check second = true := by native_decide

#print axioms OddCover.Search.checkedSecond
end OddCover.Search
