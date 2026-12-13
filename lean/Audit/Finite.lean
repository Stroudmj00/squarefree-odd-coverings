import Audit.Preserve

/-! The support bound M is quantified, never a fixed search cutoff.
Any finite list of positive moduli admits a common multiple. -/
namespace OddCover.Recursion
open OddCover.PrimeStep OddCover.Stride OddCover.Anchor

def Supported (M : Nat) (R : List Row) : Prop := ∀ r ∈ R, r.modulus ∣ M

def NecessaryOn (M k : Nat) (F : Counts → Rat) : Prop :=
  ∀ R, Supported M R → TailRows k R → Covers R → 1 ≤ F (counts R)

structure FiniteLaw (M k : Nat) (F : Counts → Rat) : Prop extends Shape F where
  pos : ∀ n, 0 ≤ F n
  necessary : NecessaryOn M k F

variable {p t M k : Nat} {F : Counts → Rat}

theorem common_multiple (R : List Row) (h : ∀ r ∈ R, 1 < r.modulus) :
    ∃ M, 0 < M ∧ Supported M R := by
  induction R with
  | nil => exact ⟨1,by decide,fun _ h => nomatch h⟩
  | cons r R ih =>
    obtain ⟨M,pos,supp⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have := h r List.mem_cons_self
    refine ⟨M*r.modulus,Nat.mul_pos pos (by omega),?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq|mem
    · subst u; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (supp u mem) (Nat.dvd_mul_right _ _)

theorem supported_slice {R : List Row} (h : Supported M R) (p i : Nat) :
    Supported M (sliceRows R p i) := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact Nat.dvd_trans (high_dvd p _) (h r ((mem_active p).mp hr).1)

theorem empty_law (full : M ∣ k) : FiniteLaw M k (fun _ => 0) := by
  refine ⟨⟨fun _ _ _ => Rat.le_refl,fun _ _ _ _ => Rat.le_refl⟩,fun _ => Rat.le_refl,?_⟩
  intro R supp later cov
  obtain ⟨r,hr,_⟩ := cov 0
  have gt := (later r hr).1
  have eq := (later r hr).2.2.2.eq_one_of_dvd (Nat.dvd_trans (supp r hr) full)
  omega

theorem finite_deficit (hp : IsOddPrime p) (law : FiniteLaw M (k*p) F)
    (R : List Row) (supp : Supported M R) (rows : TailRows k R) (cover : Covers R)
    (small : F (without p (counts R)) < 1) :
    ((p : Rat) - (counts R p : Rat)) * (1 - F (without p (counts R))) ≤
      gain F (without p (counts R)) (withPrime p (counts R)) := by
  obtain ⟨is,nd,free,size⟩ := available R p
  have len : (p : Rat) - (counts R p : Rat) ≤ ((is.map (extra R p)).length : Rat) := by
    rw [List.length_map]; exact size
  refine deficit F law.mono law.inc _ _ (is.map (extra R p))
    (fun d => total_extra R p d nd) ?_ _ len small
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨later,cov⟩ := slice_cover hp rows cover free hi
  exact Rat.le_trans (law.necessary _ (supported_slice supp p i) later cov)
    (law.mono _ _ (split_counts hp rows cover free hi))

theorem finite_prepend (hp : IsOddPrime p) (ht : t < p) (law : FiniteLaw M (k*p) F) :
    FiniteLaw M k (prepend p t F) := by
  have dg (n : Counts) : 0 ≤ gain F (without p n) (withPrime p n) :=
    (Rat.le_iff_sub_nonneg _ _).mp (law.mono _ _ (fun j => Nat.le_add_right _ _))
  refine ⟨prepend_shape ht law.toShape,fun n => step_pos ht _ (law.pos _) (dg n),?_⟩
  intro R supp rows cov
  exact threshold _ _ _ _ _ (Rat.natCast_lt_natCast.mpr ht) (law.pos _) (dg _)
    (finite_deficit hp law R supp rows cov)

def factors : List Nat → Nat
  | [] => 1
  | p :: ps => p * factors ps

def fromList (thresholds : Nat → Nat) (ps : List Nat) (F : Counts → Rat) :=
  ps.foldr (fun p G => prepend p (thresholds p) G) F

theorem finite_schedule (thresholds : Nat → Nat) (ps : List Nat)
    (ok : ∀ p ∈ ps, IsOddPrime p ∧ thresholds p < p) (law : FiniteLaw M (k*factors ps) F) :
    FiniteLaw M k (fromList thresholds ps F) := by
  induction ps generalizing k with
  | nil =>
    rw [factors,Nat.mul_one] at law
    exact law
  | cons p ps ih =>
    rw [factors,← Nat.mul_assoc] at law
    have h := ok p List.mem_cons_self
    exact finite_prepend h.1 h.2 (ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)) law)

#print axioms OddCover.Recursion.finite_schedule
end OddCover.Recursion
