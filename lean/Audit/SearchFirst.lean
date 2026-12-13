import Audit.Search

/-! Full finite evaluation for the first canonical grid. -/
namespace OddCover.Search

theorem checkedFirst : check first = true := by native_decide

#print axioms OddCover.Search.checkedFirst
end OddCover.Search
