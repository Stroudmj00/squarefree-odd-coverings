import Audit.Search

/-! Full finite evaluation for the fourth canonical grid. -/
namespace OddCover.Search

theorem checkedFourth : check fourth = true := by native_decide

#print axioms OddCover.Search.checkedFourth
end OddCover.Search
