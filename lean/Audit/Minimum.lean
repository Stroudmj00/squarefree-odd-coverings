import Audit.Signed

/-! Existence of the paper's minimum for every odd prime. -/
namespace SignedCover

theorem trial (p : Nat) (hp : OddPrime p) : Realized p p := by
  obtain ⟨pos,odd,prime⟩ := hp
  let C : System := (List.range p).map (fun a : Nat => (p,(a : Int)))
  have sf : ∀ d : Nat, d^2 ∣ p → d ≤ 1 := by
    intro d hd
    rw [Nat.pow_two] at hd
    obtain ⟨b,eq⟩ := hd
    rcases prime d (d*b) (by rw [← Nat.mul_assoc]; exact eq.symm) with h|h
    · omega
    · exact Nat.le_of_dvd (by decide) ⟨b,h.symm⟩
  refine ⟨C, ⟨?_,?_⟩,?_,?_⟩
  · intro r hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨⟨p/2, by omega, by dsimp; omega⟩,sf⟩
  · intro m ne
    simp [multiplicity,C,List.filter_map,Function.comp_def,show (p == m) = false by simp [Ne.symm ne]]
    rw [List.filter_eq_nil_iff.mpr (by simp)]
    decide
  · intro n
    have lo := Int.emod_nonneg n (show (p : Int) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos n (show 0 < (p : Int) by omega)
    let a := (n % (p : Int)).toNat
    have ha : a < p := by unfold a; omega
    refine ⟨(p,(a : Int)), List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩,?_⟩
    change n % (p : Int) = (a : Int) % (p : Int)
    rw [show (a : Int) = n % (p : Int) from Int.toNat_of_nonneg lo,Int.emod_emod]
  · simp [multiplicity,C,List.filter_map,Function.comp_def]
    rw [List.filter_eq_self.mpr (by simp),List.length_range]

theorem exists_minimum (p : Nat) (hp : OddPrime p) : ∃ k, Minimum p k := by
  suffices ∀ n, Realized p n → ∃ k, Minimum p k from this p (trial p hp)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : ∃ j, j < n ∧ Realized p j
    · obtain ⟨j,lt,hj⟩ := h
      exact ih j lt hj
    · exact ⟨n,hn,fun j hj => Nat.le_of_not_lt fun lt => h ⟨j,lt,hj⟩⟩

theorem tau_spec (p : Nat) (hp : OddPrime p) : Minimum p (tau p) := by
  have h := exists_minimum p hp
  unfold tau
  rw [dif_pos h]
  exact Classical.choose_spec h

end SignedCover
