import Audit.WideEndpoints

/-! The stronger small-prime entries are checked directly, with the
actual prime removed from each schedule. -/
namespace OddCover.Wide
open OddCover.Recursion

def narrower (p q : Nat) :=
  if q > 20000 then (q-1)/3 else
  if p = 11 then
    if 15271 ≤ q then 8192 else if 7459 ≤ q then 4096 else if 3719 ≤ q then 2048 else
    if 1879 ≤ q then 1024 else if 967 ≤ q then 512 else if 499 ≤ q then 256 else
    if 257 ≤ q then 128 else if 137 ≤ q then 64 else if 71 ≤ q then 32 else
    if 37 ≤ q then 16 else if 19 ≤ q then 8 else if 13 ≤ q then 4 else 2
  else
    if 15373 ≤ q then 8192 else if 7507 ≤ q then 4096 else if 3739 ≤ q then 2048 else
    if 1889 ≤ q then 1024 else if 971 ≤ q then 512 else if 499 ≤ q then 256 else
    if 263 ≤ q then 128 else if 137 ≤ q then 64 else if 71 ≤ q then 32 else
    if 37 ≤ q then 16 else if (if p = 23 then 19 else 23) ≤ q then 8 else
    if 11 ≤ q then 4 else 2

def exceptions : List Nat := [11,13,17,19,23]
def remaining (p : Nat) := if p = 11 then 3 else 4

def smallCheck :=
  exceptions.all fun p => checkAt (remaining p) (narrower p) (Sieve.schedule (15*p) 20)

theorem small_of_check (h : smallCheck = true) (p : Nat) (mem : p ∈ exceptions) :
    LowerBound p (p+1-remaining p) := by
  have checked := List.all_eq_true.mp h p mem
  have table : (exceptions.all fun n => Sieve.prime n && decide (7 ≤ n)) = true :=
    by decide +kernel
  obtain ⟨hp,big⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table p mem)
  have prime := (Sieve.prime_iff _).mp hp
  have ge := of_decide_eq_true big
  obtain ⟨s,fits⟩ := checked_schedule checked
  have hw : Width (remaining p) := by unfold remaining;split <;> simp [Width]
  intro C ok cover
  by_cases few : Uses p C + remaining p ≤ p
  · exact (exclude_width hw s (Nat.dvd_refl _) fits prime ge ok cover few).elim
  omega

#print axioms OddCover.Wide.small_of_check
end OddCover.Wide
