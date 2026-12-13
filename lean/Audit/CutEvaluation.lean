import Audit.CutCheck

/-! The large finite run for Part II. The trust dependency is
intentionally isolated in this file. -/
namespace OddCover.Cuts

theorem evaluated : audit (Sieve.schedule k7 20) = true := by native_decide

theorem tables : Tables := audit_sound evaluated

#print axioms OddCover.Cuts.tables
end OddCover.Cuts
