import Audit.Support

/-! A computable exact enumeration of the odd primes. The trial loop
stops as soon as the square of the trial divisor exceeds the input.
Completeness is mathematical and does not depend on a prime database. -/
namespace OddCover.Sieve
open OddCover.Recursion

def trial (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | fuel+1,d => if n < d*d then true else if n%d = 0 then false else trial n fuel (d+1)

theorem trial_spec (n fuel d : Nat) (bound : n < (d+fuel)*(d+fuel)) :
    trial n fuel d = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [Nat.add_zero] at bound
    simp only [trial,true_iff]
    intro m ge le _
    exact Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul ge ge) le) bound
  | succ f ih =>
    rw [trial]
    split
    · next h =>
      exact ⟨fun _ m ge le _ => Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul ge ge) le) h,
        fun _ => rfl⟩
    · next h =>
      split
      · next dv =>
        exact ⟨by simp,fun all => False.elim
          (all d (Nat.le_refl _) (Nat.le_of_not_lt h) (Nat.dvd_of_mod_eq_zero dv))⟩
      · next nd =>
        have b : n < (d+1+f)*(d+1+f) := by rw [show d+1+f = d+f.succ by omega];exact bound
        rw [ih _ b]
        constructor
        · intro all m ge le
          by_cases e : d = m
          · subst m;exact fun dv => nd (Nat.dvd_iff_mod_eq_zero.mp dv)
          exact all m (by omega) le
        · exact fun all m ge => all m (by omega)

def prime (n : Nat) : Bool :=
  decide (1 < n) && n%2 == 1 && trial n n 2

theorem prime_iff (n : Nat) : prime n = true ↔ IsOddPrime n := by
  have bound : n < (2+n)*(2+n) :=
    Nat.lt_of_lt_of_le (show n < 2+n by omega) (Nat.le_mul_of_pos_left _ (by omega))
  simp only [prime,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,trial_spec n n 2 bound]
  constructor
  · rintro ⟨⟨gt,od⟩,test⟩
    refine ⟨gt,od,?_⟩
    intro d hd
    have pos := Nat.pos_of_dvd_of_pos hd (by omega)
    obtain ⟨q,eq⟩ := hd
    by_cases d1 : d = 1
    · exact .inl d1
    by_cases q1 : q = 1
    · exact .inr (by rw [eq,q1,Nat.mul_one])
    have q0 : 0 < q := by
      by_cases z : q = 0
      · rw [z,Nat.mul_zero] at eq;omega
      omega
    rcases Nat.le_total d q with h|h
    · exact (test d (by omega) (by rw [eq];exact Nat.mul_le_mul_left _ h) ⟨q,eq⟩).elim
    · exact (test q (by omega) (by rw [eq];exact Nat.mul_le_mul_right _ h)
        ⟨d,eq.trans (Nat.mul_comm _ _)⟩).elim
  · intro hp
    refine ⟨⟨hp.1,hp.2.1⟩,?_⟩
    intro d ge le dvd
    rcases hp.2.2 _ dvd with h|h
    · omega
    · subst d
      have := Nat.mul_le_mul_right n ge
      omega

def schedule (k j : Nat) :=
  (List.range (2^j + 1)).filter fun n => prime n && (Nat.gcd n k == 1)

theorem mem {k j n : Nat} : n ∈ schedule k j ↔
    n ≤ 2^j ∧ IsOddPrime n ∧ n.Coprime k := by
  simp only [schedule,List.mem_filter,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
    prime_iff,beq_iff_eq,Nat.coprime_iff_gcd_eq_one]

theorem sound {k j : Nat} (large : 20 ≤ j) (t : Nat → Nat)
    (safe : ∀ n ∈ schedule k j, t n < n) :
    Schedule k j (schedule k j) t :=
  ⟨large,fun _ h => (mem.mp h).2.1,List.nodup_range.sublist List.filter_sublist,
   fun _ h => (mem.mp h).1,safe,fun _ hp cp le => mem.mpr ⟨le,hp,cp⟩⟩

end OddCover.Sieve
