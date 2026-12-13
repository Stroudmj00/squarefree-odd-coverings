import Audit.Support
import Audit.Majorize

/-! The paper's (I.4) over any finite family of coverings. The diagonal
used in the conclusion is independent of the rows and the tail length. -/
namespace OddCover.Recursion
open OddCover.Compare OddCover.PrimeStep OddCover.Dyadic OddCover.Stride

def diagonal (j : Nat) (t : Nat → Nat) : List Nat → Nat → Rat
  | [],x => (3 / ((2^j : Nat) : Rat)^2) * (x : Rat)^3
  | p::ps,x =>
    let u := diagonal j t ps x
    step p (t p) x u (diagonal j t ps (x+x) - u)

theorem flat_schedule {j d : Nat} {qs : List Nat} (pr : Primes qs)
    (ord : qs.Pairwise (· < ·)) (mem : d ∈ qs) (t : Nat → Nat)
    (ps : List Nat) (good : Primes (ps ++ qs)) (nd : (ps ++ qs).Nodup)
    (n : Counts) (x : Nat) (flat : Flat (ps ++ qs) n x) :
    fromList t ps (padded j d qs) n = diagonal j t ps x := by
  induction ps generalizing n x with
  | nil =>
    have hd := flat d (pr _ mem).1 (mem_factors (show d ∈ [] ++ qs from mem))
    exact padded_diagonal pr ord n x flat hd
  | cons p ps ih =>
    rw [List.cons_append] at good nd flat
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have ok : Primes (ps ++ qs) := fun _ h => good _ (List.mem_cons_of_mem _ h)
    have hp := good _ List.mem_cons_self
    obtain ⟨a,b,c⟩ := flat_split hp (no_repeat hp ok fresh) flat
    let F := fromList t ps (padded j d qs)
    change step p (t p) (n p) (F (without p n))
      (F (add (without p n) (withPrime p n)) - F (without p n)) = _
    unfold F
    rw [a,ih ok rest _ _ b,ih ok rest _ _ c,diagonal]

variable {k j : Nat} {ps : List Nat} {t : Nat → Nat}

theorem factors_positive {ps : List Nat} (pr : Primes ps) : 0 < factors ps := by
  induction ps with
  | nil => exact Nat.one_pos
  | cons p ps ih =>
    exact Nat.mul_pos (Nat.lt_trans Nat.one_pos (pr _ List.mem_cons_self).1)
      (ih (fun _ h => pr _ (List.mem_cons_of_mem _ h)))

theorem cost_on_labels (s : Schedule k j ps t) (B : Nat) :
    ∃ H : Nat, B < H ∧ ∃ F : Counts → Rat, Shape F ∧ (∀ n, 0 ≤ F n) ∧
      (∀ x n, (∀ d, d < H → n d = x) → F n = diagonal j t ps x) ∧
      ∀ R : List Row, TailRows k R → (∀ r ∈ R, r.modulus ≤ B) → Covers R → 1 ≤ F (counts R) := by
  obtain ⟨qs,ord,prime,lo,⟨d,mem⟩,sup⟩ := extend_schedule s B
  let M := k * factors ps * factors qs
  have law : FiniteLaw M (k * factors ps) (padded j d qs) :=
    padded_law s.large qs ord prime lo (Nat.dvd_refl _) d
  have final := finite_schedule t ps (fun p hp => ⟨s.primes p hp,s.thresholds p hp⟩) law
  have good : Primes (ps ++ qs) := by
    intro p h
    rcases List.mem_append.mp h with a|b
    · exact s.primes _ a
    exact prime _ b
  have nd : (ps ++ qs).Nodup := by
    refine List.nodup_append.mpr ⟨s.distinct,List.Pairwise.imp Nat.ne_of_lt ord,?_⟩
    intro p hp q hq
    have := s.limit _ hp
    have := lo _ hq
    omega
  refine ⟨B + factors (ps ++ qs) + 1,by omega,_,final.toShape,final.pos,?_,
    fun R rows cap cov => final.necessary R (sup R rows cap) rows cov⟩
  intro x n hx
  apply flat_schedule prime ord mem t ps good nd
  intro a _ dv
  have := Nat.le_of_dvd (factors_positive good) dv
  exact hx a (by omega)

theorem cost_exists (s : Schedule k j ps t) (B : Nat) :
    ∃ F : Counts → Rat, Shape F ∧ (∀ n, 0 ≤ F n) ∧
      (∀ x, F (fun _ => x) = diagonal j t ps x) ∧
      ∀ R : List Row, TailRows k R → (∀ r ∈ R, r.modulus ≤ B) → Covers R → 1 ≤ F (counts R) := by
  obtain ⟨H,_,F,hf,pos,flat,law⟩ := cost_on_labels s B
  exact ⟨F,hf,pos,fun x => flat x _ (fun _ _ => rfl),law⟩

def ceiling (Rs : List (List Row)) :=
  (Rs.flatMap (fun R => R.map Row.modulus)).sum

theorem ceiling_bound {Rs : List (List Row)} {R : List Row} (h : R ∈ Rs) :
    ∀ r ∈ R, r.modulus ≤ ceiling Rs := by
  intro r mem
  exact within_sum _ _ (List.mem_flatMap.mpr ⟨R,h,List.mem_map.mpr ⟨r,mem,rfl⟩⟩)

/-- No upper bound on the moduli occurs in this statement. -/
theorem comparison (s : Schedule k j ps t) (Rs : List (List Row))
    (valid : ∀ R ∈ Rs, TailRows k R ∧ Covers R)
    (L : List Nat) (len : Rs.length = L.length)
    (major : ∀ d a, hinge (Rs.map counts) d a ≤ excess L a) :
    (Rs.length : Rat) ≤ (L.map (diagonal j t ps)).sum := by
  obtain ⟨F,hf,_,diag,law⟩ := cost_exists s (ceiling Rs)
  let js := List.range (ceiling Rs+1)
  have support : ∀ n ∈ Rs.map counts, ∀ i, i ∉ js → n i = 0 := by
    intro n hn i out
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hn
    apply List.count_eq_zero_of_not_mem
    intro he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact out (List.mem_range.mpr (Nat.lt_succ_of_le (ceiling_bound hR _ hr)))
  have necessary : ∀ n ∈ Rs.map counts, 1 ≤ F n := by
    intro n hn
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hn
    exact law R (valid _ hR).1 (ceiling_bound hR) (valid _ hR).2
  have h := majorization hf _ L js List.nodup_range (by rw [List.length_map,len])
    support (fun d _ a => major d a) necessary
  rw [List.length_map] at h
  have eq : (fun a => F (fun _ => a)) = diagonal j t ps := funext diag
  rwa [eq] at h

#print axioms OddCover.Recursion.comparison
end OddCover.Recursion
