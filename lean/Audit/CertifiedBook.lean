import Audit.StartingLaw

/-! The complete price law for a route from a checked cut down to
the digits at 11 or the rectangles at 11 and 13. -/
namespace OddCover.Cuts
open OddCover.Ledger

def lastK (k : Nat) : List Nat → Nat
  | [] => k
  | p::ps => lastK (k*p) ps

theorem through_sound {m k : Nat} {ps : List Nat} {ns : List Node}
    (valid : approved m ps ns = true) (data : Data (lastK k ps) ns) :
    Law k m (through m ps ns) := by
  induction ps generalizing m k with
  | nil => exact start_sound valid data
  | cons p ps ih =>
    rw [approved,Bool.and_eq_true,Bool.and_eq_true] at valid
    exact carry_sound ((Sieve.prime_iff _).mp valid.1.1)
      valid.2 (ih (k := k*p) valid.1.2 data)

structure Certified (k m : Nat) (T : Book) : Prop where
  law : Law k m T
  good : ∀ f ∈ T.rays, Good f
  scale : T.scale = 1000000000
  nonneg : 0 ≤ T.base
  cap : T.base ≤ T.scale

theorem book_sound {k m : Nat} {ps : List Nat} {ns : List Node}
    (checks : auditBook m ps ns = true) (data : Data (lastK k ps) ns) :
    Certified k m (book m ps ns) := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨shapes,basic⟩ := Bool.and_eq_true_iff.mp right
  obtain ⟨s,h,l⟩ := of_decide_eq_true basic
  exact ⟨compress_sound b (through_sound a data),
    fun f hf => Ray.good (List.all_eq_true.mp shapes f hf),s,h,l⟩

def priceCheck : Bool :=
  auditBook 16 [13,17] nodes3 &&
  (auditBook 16 [13,17,19] nodes4 &&
  (auditBook 32 [17,19,23] nodes5 &&
  (auditBook 32 [17,19,23,29] nodes6 && auditBook 32 [17,19,23,29,31] nodes7)))

def Books : Prop :=
  Certified 1155 16 one3 ∧ Certified 1155 16 one4 ∧ Certified 15015 32 two5 ∧
    Certified 15015 32 two6 ∧ Certified 15015 32 two7

theorem books_sound (data : Tables) (h : priceCheck = true) : Books := by
  obtain ⟨d3,d4,d5,d6,d7⟩ := data
  simp only [priceCheck,Bool.and_eq_true] at h
  obtain ⟨h3,h4,h5,h6,h7⟩ := h
  exact ⟨book_sound (k := 1155) h3 d3,book_sound (k := 1155) h4 d4,
    book_sound (k := 15015) h5 d5,book_sound (k := 15015) h6 d6,book_sound (k := 15015) h7 d7⟩

#print axioms OddCover.Cuts.books_sound
end OddCover.Cuts
