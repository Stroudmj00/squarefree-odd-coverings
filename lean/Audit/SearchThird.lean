import Audit.Search

/-! Full finite evaluation for the third canonical grid. -/
namespace OddCover.Search

theorem checkedThird : check third = true := by native_decide

#print axioms OddCover.Search.checkedThird
end OddCover.Search
