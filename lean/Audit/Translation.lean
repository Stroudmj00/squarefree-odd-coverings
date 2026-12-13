import Audit.Minimum
import Audit.Upper

/-! Equivalence between the signed congruence statement and the internal
divisibility statement. This file does not use native evaluation. -/
namespace SignedCover

theorem prime_iff (p : Nat) : OddPrime p ↔ OddCover.IsOddPrime p := by
  constructor
  · rintro ⟨pos,odd,pr⟩
    refine ⟨pos,odd,?_⟩
    rintro a ⟨b,hb⟩
    rcases pr a b hb.symm with ha|hb'
    · exact Or.inl ha
    · rw [hb',Nat.mul_one] at hb
      exact Or.inr hb.symm
  · rintro ⟨pos,odd,pr⟩
    refine ⟨pos,odd,?_⟩
    intro a b eq
    rcases pr a ⟨b,eq.symm⟩ with ha|ha
    · exact Or.inl ha
    · subst a
      exact Or.inr (Nat.mul_left_cancel (by omega : 0 < p)
        (eq.trans (Nat.mul_one p).symm))

theorem nodup_iff (l : List Nat) : l.Nodup ↔ ∀ x, l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons,ih]
    constructor
    · rintro ⟨fresh,le⟩ x
      rw [List.count_cons]
      by_cases e : a = x
      · subst x
        simp [List.count_eq_zero_of_not_mem fresh]
      · simpa [e] using le x
    · intro h
      constructor
      · intro mem
        have pos := List.count_pos_iff.mpr mem
        have le := h a
        simp at le
        omega
      · intro x
        have le := h x
        rw [List.count_cons] at le
        omega

theorem outside (p : Nat) (l : List Nat) :
    (l.filter (fun m => m != p)).Nodup ↔ ∀ m, m ≠ p → l.count m ≤ 1 := by
  rw [nodup_iff]
  constructor
  · intro h m hm
    have le := h m
    rw [List.count_filter (by simp [hm])] at le
    exact le
  · intro h m
    by_cases hm : m = p
    · subst m
      have gone : p ∉ l.filter (fun m => m != p) := by simp
      rw [List.count_eq_zero_of_not_mem gone]
      decide
    · rw [List.count_filter (by simp [hm])]
      exact h m hm

theorem conditions (m : Nat) :
    ((∃ k : Nat, 0 < k ∧ m = 2*k+1) ∧ ∀ d : Nat, d^2 ∣ m → d ≤ 1) ↔
    1 < m ∧ m % 2 = 1 ∧ OddCover.Squarefree m := by
  constructor
  · rintro ⟨⟨k,pos,eq⟩,sf⟩
    refine ⟨by omega,by omega,?_⟩
    intro d hd dvd
    have := sf d (by rw [Nat.pow_two];exact dvd)
    omega
  · rintro ⟨pos,odd,sf⟩
    refine ⟨⟨m/2,by omega,by omega⟩,?_⟩
    intro d dvd
    rw [Nat.pow_two] at dvd
    exact Nat.le_of_not_gt fun h => sf d h dvd

theorem same_counts {α : Type} (l : List α) (f : α → Nat × Int) (g : α → OddCover.Row)
    (mods : ∀ x, (f x).1 = (g x).modulus) (p : Nat) :
    multiplicity p (l.map f) = OddCover.Uses p (l.map g) := by
  unfold multiplicity OddCover.Uses
  rw [List.count_eq_length_filter,List.map_map,List.filter_map,List.filter_map,
    List.length_map,List.length_map]
  simp [Function.comp_def,mods]

theorem same_rules {α : Type} (l : List α) (f : α → Nat × Int) (g : α → OddCover.Row)
    (mods : ∀ x, (f x).1 = (g x).modulus) (p : Nat) :
    Valid p (l.map f) ↔ OddCover.Allowed p (l.map g) := by
  unfold Valid OddCover.Allowed
  rw [outside]
  simp only [List.forall_mem_map, conditions, mods, same_counts l f g mods, OddCover.Uses]

theorem same_cover {α : Type} (l : List α) (f : α → Nat × Int) (g : α → OddCover.Row)
    (mods : ∀ x, (f x).1 = (g x).modulus)
    (res : ∀ x, 1 < (g x).modulus →
      (f x).2 % ((g x).modulus : Int) = ((g x).residue : Int) % ((g x).modulus : Int))
    {p : Nat} (valid : OddCover.Allowed p (l.map g)) :
    Covers (l.map f) ↔ OddCover.Covers (l.map g) := by
  have hit (x : α) (hx : x ∈ l) (n : Int) :
      n % ((f x).1 : Int) = (f x).2 % ((f x).1 : Int) ↔ OddCover.Hits n (g x) := by
    have pos := (valid.1 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)).1
    rw [mods,res x pos,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      OddCover.Hits,Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h n
    obtain ⟨r,hr,eq⟩ := h n
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact ⟨g x, List.mem_map.mpr ⟨x,hx,rfl⟩, (hit x hx n).mp eq⟩
  · intro h n
    obtain ⟨r,hr,eq⟩ := h n
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact ⟨f x, List.mem_map.mpr ⟨x,hx,rfl⟩, (hit x hx n).mpr eq⟩

def reduce (r : Nat × Int) : OddCover.Row := ⟨r.1,(r.2 % (r.1 : Int)).toNat⟩

def liftRow (r : OddCover.Row) : Nat × Int := (r.modulus,(r.residue : Int))

theorem reduce_residue (x : Nat × Int) (pos : 1 < (reduce x).modulus) :
    (id x).2 % ((reduce x).modulus : Int) =
    ((reduce x).residue : Int) % ((reduce x).modulus : Int) := by
  change 1 < x.1 at pos
  have lo := Int.emod_nonneg x.2 (show (x.1 : Int) ≠ 0 by omega)
  change x.2 % (x.1 : Int) = ((x.2 % (x.1 : Int)).toNat : Int) % (x.1 : Int)
  rw [Int.toNat_of_nonneg lo,Int.emod_emod]

/-- Both descriptions realize exactly the same occurrence counts. -/
theorem realized_iff (p k : Nat) : Realized p k ↔ OddCover.Attained p k := by
  constructor
  · rintro ⟨C,valid,cover,count⟩
    have rules := same_rules C id reduce (fun _ => rfl) p
    have counts := same_counts C id reduce (fun _ => rfl) p
    rw [List.map_id] at rules counts
    have v := rules.mp valid
    have cov := same_cover C id reduce (fun _ => rfl) reduce_residue v
    rw [List.map_id] at cov
    exact ⟨C.map reduce,v,cov.mp cover,counts.symm.trans count⟩
  · rintro ⟨C,valid,cover,count⟩
    have rules := same_rules C liftRow id (fun _ => rfl) p
    have counts := same_counts C liftRow id (fun _ => rfl) p
    have v : OddCover.Allowed p (C.map id) := by rwa [List.map_id]
    have cov := same_cover C liftRow id (fun _ => rfl) (fun _ _ => rfl) v
    rw [List.map_id] at rules counts cov
    exact ⟨C.map liftRow,rules.mpr valid,cov.mpr cover,counts.trans count⟩

theorem six_suffice : Realized 7 6 := (realized_iff 7 6).mpr OddCover.six_attained

theorem lower_iff (p k : Nat) (hp : OddPrime p) :
    k ≤ tau p ↔ OddCover.LowerBound p k := by
  constructor
  · intro h C valid cover
    exact Nat.le_trans h ((tau_spec p hp).2 _ ((realized_iff p _).mpr ⟨C,valid,cover,rfl⟩))
  · intro h
    obtain ⟨C,valid,cover,count⟩ := (realized_iff p _).mp (tau_spec p hp).1
    rw [← count]
    exact h C valid cover

theorem exact_iff (p k : Nat) (hp : OddPrime p) :
    tau p = k ↔ OddCover.Exact p k := by
  constructor
  · intro eq
    subst k
    exact ⟨(realized_iff p _).mp (tau_spec p hp).1,(lower_iff p _ hp).mp (Nat.le_refl _)⟩
  · rintro ⟨attained,lower⟩
    exact Nat.le_antisymm ((tau_spec p hp).2 k ((realized_iff p k).mpr attained))
      ((lower_iff p k hp).mpr lower)

end SignedCover
