import Audit.Single
import Audit.PrimeStep

/-! Necessary rational prices for actual coverings after adjoining one
prime. Labels at most one or divisible by p are zeroed in both suffix inputs. -/
namespace OddCover.Recursion
open OddCover.Rect OddCover.Anchor OddCover.Stride OddCover.PrimeStep

abbrev Counts := Nat → Nat

def counts (R : List Row) : Counts := fun d => Uses d R

def Necessary (k : Nat) (F : Counts → Rat) : Prop :=
  ∀ R, TailRows k R → Covers R → 1 ≤ F (counts R)

def without (p : Nat) (N : Counts) : Counts := fun d => if d ≤ 1 ∨ p ∣ d then 0 else N d
def withPrime (p : Nat) (N : Counts) : Counts := fun d => if d ≤ 1 ∨ p ∣ d then 0 else N (d*p)
def extra (R : List Row) (p i : Nat) : Counts := fun d =>
  if d ≤ 1 ∨ p ∣ d then 0 else line R p d i

def prepend (p : Nat) (t : Rat) (F : Counts → Rat) (N : Counts) : Rat :=
  step p t (N p) (F (without p N)) (gain F (without p N) (withPrime p N))

variable {p k : Nat} {R : List Row} {is : List Nat}

theorem absent (prime : IsOddPrime p) (later : TailRows (k*p) R)
    {d : Nat} (bad : d ≤ 1 ∨ p ∣ d) : Uses d R = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have gt := (later r hr).1
  have pd := bad.resolve_left (by omega)
  have eq := (Nat.Coprime.coprime_dvd_left pd (later r hr).2.2.2).eq_one_of_dvd
    (Nat.dvd_mul_left p k)
  have := prime.1
  omega

theorem available (R : List Row) (p : Nat) :
    ∃ is : List Nat, is.Nodup ∧ Free R p is ∧ (p : Rat) - (Uses p R : Rat) ≤ is.length := by
  by_cases enough : Uses p R ≤ p
  · obtain ⟨is,nd,len,h⟩ := digit_list R p (p-Uses p R) (by omega)
    have e : (p : Rat) = ((is.length + Uses p R : Nat) : Rat) := by
      exact congrArg (fun n : Nat => (n : Rat)) (show p = is.length + Uses p R by omega)
    rw [Rat.natCast_add] at e
    exact ⟨is,nd,h,by grind only⟩
  refine ⟨[],List.Pairwise.nil,(fun _ h => nomatch h),?_⟩
  have h := Rat.natCast_le_natCast.mpr (show p ≤ Uses p R by omega)
  change (p : Rat) - (Uses p R : Rat) ≤ 0
  grind only

theorem split_counts (prime : IsOddPrime p) (rows : TailRows k R) (cover : Covers R)
    (free : Free R p is) {i : Nat} (hi : i ∈ is) (d : Nat) :
    counts (sliceRows R p i) d ≤ without p (counts R) d + extra R p i d := by
  unfold without extra counts
  by_cases pd : d ≤ 1 ∨ p ∣ d
  · rw [absent prime (slice_cover prime rows cover free hi).1 pd]
    exact Nat.zero_le _
  rw [if_neg pd,if_neg pd]
  exact slice_count prime R d i (free i hi).1

theorem total_extra (R : List Row) (p d : Nat) (nd : is.Nodup) :
    total (is.map (extra R p)) d ≤ withPrime p (counts R) d := by
  by_cases pd : d ≤ 1 ∨ p ∣ d
  · clear nd
    induction is with
    | nil => exact Nat.zero_le _
    | cons i is ih =>
      simp only [List.map_cons,total,extra,if_pos pd,Nat.zero_add]
      exact ih
  have eq : total (is.map (extra R p)) d = Mass is (line R p d) := by
    clear nd
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,total,extra,if_neg pd,Mass,List.sum_cons] at ih ⊢
      rw [ih]
  rw [eq]
  unfold withPrime
  rw [if_neg pd]
  exact line_budget R p d nd

theorem prepend_necessary (prime : IsOddPrime p) (t : Rat) (ht : t < (p : Rat))
    (F : Counts → Rat) (pos : ∀ n, 0 ≤ F n) (mono : MonotoneCost F)
    (idiff : IncreasingDifferences F) (suffixLaw : Necessary (k*p) F) :
    Necessary k (prepend p t F) := by
  intro R rows cover
  obtain ⟨is,nd,free,size⟩ := available R p
  have positive := pos (without p (counts R))
  have len : (p : Rat) - (counts R p : Rat) ≤ ((is.map (extra R p)).length : Rat) := by
    rw [List.length_map]; exact size
  refine one_prime F mono idiff (without p (counts R)) (withPrime p (counts R))
    (is.map (extra R p)) (fun d => total_extra R p d nd) ?_ p t _ ht len positive
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨later,cov⟩ := slice_cover prime rows cover free hi
  exact Rat.le_trans (suffixLaw _ later cov) (mono _ _ (split_counts prime rows cover free hi))

#print axioms OddCover.Recursion.prepend_necessary
end OddCover.Recursion
