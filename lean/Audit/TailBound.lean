import Audit.Block

/-! The global bound follows by a finite backward induction over all
dyadic intervals needed for a given strictly increasing prime list. -/
namespace OddCover.Dyadic
open OddCover.Tail OddCover.Recursion
set_option maxHeartbeats 700000

theorem partition_at (b : Nat) (ps : List Nat) (ord : ps.Pairwise (· < ·)) :
    ∃ us vs : List Nat, ps = us ++ vs ∧ (∀ p ∈ us, p ≤ b) ∧ ∀ p ∈ vs, b < p := by
  induction ps with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp ord
    by_cases h : p ≤ b
    · obtain ⟨us,vs,eq,a,c⟩ := ih rest
      refine ⟨p::us,vs,by rw [eq];rfl,?_,c⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact h
      exact a q mem
    refine ⟨[],p::ps,rfl,by simp,?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    have := low q mem
    omega

theorem combine {j : Nat} (us vs : List Nat) (hj : 20 ≤ j) (bl : Block (2^j) us)
    (later : coefficient vs * ((2^(j+1) : Nat) : Rat)^2 ≤ 3) :
    coefficient (us ++ vs) * ((2^j : Nat) : Rat)^2 ≤ 3 := by
  obtain ⟨lo,hi,cap⟩ := block_bounds hj bl
  have h := block_step _ _ _ cap hi lo later
  rw [Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat] at h
  rw [coefficient_append]
  have id (a b c n : Rat) :
      4*((a+b*c)*n^2) = 4*(a*n^2) + b*(c*(n*2)^2) := by grind only
  have e := id (coefficient us) (multiplier us) (coefficient vs) ((2^j : Nat) : Rat)
  grind only

theorem bounded {j : Nat} (length : Nat) (hj : 20 ≤ j) (ps : List Nat)
    (ord : ps.Pairwise (· < ·)) (pr : Primes ps)
    (range : ∀ p ∈ ps, 2^j < p ∧ p ≤ 2^(j+length)) :
    coefficient ps * ((2^j : Nat) : Rat)^2 ≤ 3 := by
  induction length generalizing j ps with
  | zero =>
    cases ps with
    | nil => rw [coefficient,Rat.zero_mul]; grind
    | cons p ps =>
      have := range p List.mem_cons_self
      simp only [Nat.add_zero] at this
      omega
  | succ length ih =>
    obtain ⟨us,vs,rfl,upper,lower⟩ := partition_at (2^(j+1)) ps ord
    obtain ⟨left,right,_⟩ := List.pairwise_append.mp ord
    have a (p : Nat) (mem : p ∈ us) := List.mem_append.mpr
      (Or.inl mem : p ∈ us ∨ p ∈ vs)
    have b (p : Nat) (mem : p ∈ vs) := List.mem_append.mpr
      (Or.inr mem : p ∈ us ∨ p ∈ vs)
    have bl : Block (2^j) us := by
      refine ⟨fun p h => pr p (a p h), List.Pairwise.imp Nat.ne_of_lt left,?_⟩
      intro p h
      refine ⟨(range p (a p h)).1,?_⟩
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact upper p h
    apply combine _ _ hj bl
    apply ih (by omega) vs right (fun p h => pr p (b p h))
    intro p h
    rw [show j+1+length = j+length.succ by omega]
    exact ⟨lower p h,(range p (b p h)).2⟩

theorem tail_bound {j : Nat} (hj : 20 ≤ j) (ps : List Nat) (ord : ps.Pairwise (· < ·))
    (pr : Primes ps) (lo : ∀ p ∈ ps, 2^j < p) :
    coefficient ps ≤ 3 / ((2^j : Nat) : Rat)^2 := by
  have within (p : Nat) (h : p ∈ ps) : p ≤ ps.sum := by
    clear ord pr lo
    induction ps with
    | nil => simp at h
    | cons q qs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h
      · omega
      have := ih h
      omega
  have range (p : Nat) (h : p ∈ ps) : 2^j < p ∧ p ≤ 2^(j+ps.sum) :=
    ⟨lo _ h, Nat.le_trans (within _ h) (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_of_lt Nat.lt_two_pow_self))⟩
  have m := bounded ps.sum hj ps ord pr range
  have np : (0 : Rat) < ((2^j : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
  have pos := Rat.mul_pos np np
  have sq : (0 : Rat) < ((2^j : Nat) : Rat)^2 := by grind only
  apply cancel sq
  rwa [Rat.div_mul_cancel (by grind)]

def padded (j d : Nat) (ps : List Nat) (n : Counts) :=
  tailCost ps n + cubeAt d (3 / ((2^j : Nat) : Rat)^2 - coefficient ps) n

theorem padded_law {M k j : Nat} (hj : 20 ≤ j) (ps : List Nat) (ord : ps.Pairwise (· < ·))
    (pr : Primes ps) (lo : ∀ p ∈ ps, 2^j < p) (full : M ∣ k * factors ps) (d : Nat) :
    FiniteLaw M k (padded j d ps) := by
  have base := tail_law pr full
  have extra := (Rat.le_iff_sub_nonneg _ _).mp (tail_bound hj ps ord pr lo)
  have inc (n : Counts) : tailCost ps n ≤ padded j d ps n := by
    have h := Rat.mul_nonneg extra (Rat.pow_nonneg (n:=3)
      (show 0 ≤ (n d : Rat) from Rat.natCast_nonneg))
    unfold padded cubeAt
    grind only
  exact ⟨plus_shape base.toShape (cube_shape d extra),
    fun n => Rat.le_trans (base.pos _) (inc n),
    fun R supp rows cov => Rat.le_trans (base.necessary R supp rows cov) (inc _)⟩

theorem padded_diagonal {j d : Nat} {ps : List Nat} (pr : Primes ps)
    (ord : ps.Pairwise (· < ·)) (n : Counts) (x : Nat) (flat : Flat ps n x) (hd : n d = x) :
    padded j d ps n = (3 / ((2^j : Nat) : Rat)^2) * (x : Rat)^3 := by
  unfold padded cubeAt
  rw [tail_diagonal pr (List.Pairwise.imp Nat.ne_of_lt ord) n x flat,hd]
  grind only

#print axioms OddCover.Dyadic.tail_bound
#print axioms OddCover.Dyadic.padded_law
end OddCover.Dyadic
