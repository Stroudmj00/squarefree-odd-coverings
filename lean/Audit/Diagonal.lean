import Audit.Cubic

/-! The finite backwards construction has exactly the diagonal claimed
in Part I on relevant labels. Inputs off those labels are arbitrary. -/
namespace OddCover.Recursion
open OddCover.Tail OddCover.PrimeStep
set_option maxHeartbeats 800000

def Primes (ps : List Nat) := ∀ p ∈ ps, IsOddPrime p

theorem coprime_primes {p q : Nat} (hp : IsOddPrime p) (hq : IsOddPrime q) (ne : p ≠ q) :
    p.Coprime q := by
  have a := hp.2.2 _ (Nat.gcd_dvd_left p q)
  have b := hq.2.2 _ (Nat.gcd_dvd_right p q)
  exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)

theorem no_repeat {p : Nat} {ps : List Nat} (hp : IsOddPrime p)
    (ok : Primes ps) (absent : p ∉ ps) : p.Coprime (factors ps) := by
  induction ps with
  | nil => exact Nat.coprime_one_right _
  | cons q qs ih =>
    have ne : p ≠ q := fun h => absent (List.mem_cons.mpr (Or.inl h))
    have notin : p ∉ qs := fun h => absent (List.mem_cons_of_mem _ h)
    exact (coprime_primes hp (ok q List.mem_cons_self) ne).mul_right
      (ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)) notin)

def Flat (ps : List Nat) (n : Counts) (x : Nat) : Prop :=
  ∀ d, 1 < d → d ∣ factors ps → n d = x

theorem flat_split {p x : Nat} {ps : List Nat} {n : Counts} (hp : IsOddPrime p)
    (cop : p.Coprime (factors ps)) (h : Flat (p::ps) n x) :
    n p = x ∧ Flat ps (without p n) x ∧ Flat ps (add (without p n) (withPrime p n)) (x+x) := by
  have each (d : Nat) (gt : 1 < d) (dv : d ∣ factors ps) :
      without p n d = x ∧ withPrime p n d = x := by
    have a := hp.1
    have bad : ¬ (d ≤ 1 ∨ p ∣ d) := by
      rintro (le|pd)
      · omega
      have := cop.eq_one_of_dvd (Nat.dvd_trans pd dv)
      omega
    dsimp only [without,withPrime]
    rw [if_neg bad,if_neg bad]
    refine ⟨h d gt (Nat.dvd_trans dv (Nat.dvd_mul_left _ p)),h _ ?_ ?_⟩
    · have := Nat.mul_le_mul gt a
      omega
    · rw [Nat.mul_comm d p]
      exact Nat.mul_dvd_mul_left p dv
  refine ⟨h p hp.1 (Nat.dvd_mul_right _ _),fun d gt dv => (each d gt dv).1,?_⟩
  intro d gt dv
  dsimp only [add]
  rw [(each d gt dv).1,(each d gt dv).2]

def weight (p : Nat) : Rat := 21*(p : Rat)⁻¹/2
def charge (p : Nat) : Rat := 2*((p : Rat)⁻¹)^3

def coefficient : List Nat → Rat
  | [] => 0
  | p :: ps => (1+weight p)*coefficient ps + charge p

def tailCost : List Nat → Counts → Rat
  | [] => fun _ => 0
  | p :: ps => cubic p (tailCost ps)

theorem tail_law {M k : Nat} {ps : List Nat} (ok : Primes ps)
    (full : M ∣ k * factors ps) : FiniteLaw M k (tailCost ps) := by
  induction ps generalizing k with
  | nil =>
    rw [factors,Nat.mul_one] at full
    exact empty_law full
  | cons p ps ih =>
    rw [factors,← Nat.mul_assoc] at full
    exact finite_cubic (ok _ List.mem_cons_self)
      (ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)) full)

theorem tail_diagonal {ps : List Nat} (ok : Primes ps) (nd : ps.Nodup)
    (n : Counts) (x : Nat) (flat : Flat ps n x) :
    tailCost ps n = coefficient ps * (x : Rat)^3 := by
  induction ps generalizing n x with
  | nil => rw [coefficient,Rat.zero_mul];rfl
  | cons p ps ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have hp := ok p List.mem_cons_self
    have tail : Primes ps := fun _ h => ok _ (List.mem_cons_of_mem _ h)
    obtain ⟨one,a,b⟩ := flat_split hp (no_repeat hp tail fresh) flat
    have ea := ih tail rest _ _ a
    have eb := ih tail rest _ _ b
    rw [Rat.natCast_add,show (x : Rat)+x = 2*x by grind only] at eb
    have eq := cubic_identity p (tailCost ps) n
    have gd : gain (tailCost ps) (without p n) (withPrime p n) =
        coefficient ps * (2*x : Rat)^3 - coefficient ps * (x : Rat)^3 :=
      by
        change tailCost ps (add (without p n) (withPrime p n)) - tailCost ps (without p n) = _
        rw [eb,ea]
    rw [ea,gd,one,diagonal_update] at eq
    rw [tailCost,coefficient]
    have boost : 2*(1+weight p) = 2 + 21*(p : Rat)⁻¹ := by
      have e : weight p * 2 = 21*(p : Rat)⁻¹ := Rat.div_mul_cancel (by grind)
      grind only
    have id (s v : Rat) : 2 * (((1+weight p)*s + charge p) * v) =
        ((2+21*(p : Rat)⁻¹)*s + 4*((p : Rat)⁻¹)^3)*v := by
      rw [← boost]
      unfold charge
      grind only
    have := id (coefficient ps) ((x : Rat)^3)
    grind only

#print axioms OddCover.Recursion.tail_diagonal
end OddCover.Recursion
