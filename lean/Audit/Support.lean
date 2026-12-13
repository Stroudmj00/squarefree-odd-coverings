import Audit.TailBound

/-! A common finite prime support for arbitrarily many finite rows.
The small prime list may include unused primes. No maximum modulus
or common period is imposed in the final comparison. -/
namespace OddCover.Recursion
open OddCover.Dyadic OddCover.Stride

theorem odd_part {a b : Nat} (dv : a ∣ b) (odd : b % 2 = 1) : a % 2 = 1 := by
  by_cases zero : a % 2 = 0
  · have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero zero) dv)
    omega
  omega

theorem odd_factor (n : Nat) (gt : 1 < n) (odd : n % 2 = 1) :
    ∃ p, IsOddPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prime : IsOddPrime n
    · exact ⟨n,prime,Nat.dvd_refl _⟩
    have ex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro no
      apply prime
      refine ⟨gt,odd,?_⟩
      intro d hd
      by_cases h : d = 1
      · exact Or.inl h
      exact Or.inr (Classical.byContradiction (fun bad => no ⟨d,hd,h,bad⟩))
    obtain ⟨d,hd,not1,ne⟩ := ex
    have le := Nat.le_of_dvd (by omega : 0 < n) hd
    have pos := Nat.pos_of_dvd_of_pos hd (by omega)
    obtain ⟨p,hp,dv⟩ := ih d (by omega) (by omega) (odd_part hd odd)
    exact ⟨p,hp,Nat.dvd_trans dv hd⟩

theorem fac_dvd {a n : Nat} (pos : 0 < a) (le : a ≤ n) : a ∣ fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    by_cases eq : a = n+1
    · subst a; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem next_prime (n : Nat) : ∃ p, IsOddPrime p ∧ n < p := by
  have fp (m : Nat) : 0 < fac m := by
    induction m with
    | zero => exact Nat.one_pos
    | succ m ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  have := fp n
  obtain ⟨p,hp,dv⟩ := odd_factor (2 * fac n + 1) (by omega) (by omega)
  refine ⟨p,hp,?_⟩
  have gt := hp.1
  by_cases le : p ≤ n
  · have d := Nat.dvd_trans (fac_dvd (by omega) le) (Nat.dvd_mul_left _ 2)
    have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right d).mpr dv)
    omega
  omega

theorem squarefree_product {m N : Nat} (pos : 0 < m) (odd : m % 2 = 1)
    (sf : Squarefree m) (all : ∀ p, IsOddPrime p → p ∣ m → p ∣ N) : m ∣ N := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases one : m = 1
    · subst m; exact Nat.one_dvd _
    obtain ⟨p,hp,div⟩ := odd_factor m (by omega) odd
    have gt := hp.1
    have part := Nat.div_dvd_of_dvd div
    have smaller := Nat.div_lt_self pos gt
    have positive := Nat.div_pos (Nat.le_of_dvd pos div) (by omega)
    have tail := ih (m/p) smaller positive (odd_part part odd)
      (fun d hd h => sf d hd (Nat.dvd_trans h part))
      (fun q prime h => all _ prime (Nat.dvd_trans h part))
    have cop : p.Coprime (m/p) := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      rcases hp.2.2 _ (Nat.gcd_dvd_left p (m/p)) with h|h
      · exact h
      have dv := Nat.gcd_dvd_right p (m/p)
      rw [h] at dv
      have bad := Nat.mul_dvd_mul dv (Nat.dvd_refl p)
      rw [Nat.div_mul_cancel div] at bad
      exact False.elim (sf p gt bad)
    have res := cop.symm.mul_dvd_of_dvd_of_dvd tail (all _ hp div)
    rwa [Nat.div_mul_cancel div] at res

theorem mem_factors {p : Nat} {ps : List Nat} (h : p ∈ ps) : p ∣ factors ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rw [factors]
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih mem) (Nat.dvd_mul_left _ _)

structure Schedule (k j : Nat) (ps : List Nat) (t : Nat → Nat) : Prop where
  large : 20 ≤ j
  primes : Primes ps
  distinct : ps.Nodup
  limit : ∀ p ∈ ps, p ≤ 2^j
  thresholds : ∀ p ∈ ps, t p < p
  complete : ∀ p, IsOddPrime p → p.Coprime k → p ≤ 2^j → p ∈ ps

theorem extend_schedule {k j : Nat} {ps : List Nat} {t : Nat → Nat}
    (S : Schedule k j ps t) (B : Nat) :
    ∃ qs : List Nat, qs.Pairwise (· < ·) ∧ Primes qs ∧ (∀ q ∈ qs, 2^j < q) ∧
      (∃ q, q ∈ qs) ∧ ∀ R : List Row, TailRows k R → (∀ r ∈ R, r.modulus ≤ B) →
        Supported (k*factors ps*factors qs) R := by
  classical
  obtain ⟨a,prime,gt⟩ := next_prime (2^j)
  let qs := (List.range (B+a+1)).filter fun q => decide (IsOddPrime q ∧ 2^j < q)
  have mem (p : Nat) : p ∈ qs ↔ p < B+a+1 ∧ IsOddPrime p ∧ 2^j < p := by simp [qs]
  refine ⟨qs,List.pairwise_lt_range.filter _,fun _ h => ((mem _).mp h).2.1,
    fun _ h => ((mem _).mp h).2.2,⟨a,(mem _).mpr ⟨by omega,prime,gt⟩⟩,?_⟩
  intro R rows cap r hr
  obtain ⟨big,odd,sf,cp⟩ := rows r hr
  apply squarefree_product (by omega) odd sf
  intro p hp dv
  have small := Nat.le_of_dvd (by omega : 0 < r.modulus) dv
  have := cap r hr
  by_cases h : p ≤ 2^j
  · have d := mem_factors (S.complete p hp (Nat.Coprime.coprime_dvd_left dv cp) h)
    exact Nat.dvd_trans (Nat.dvd_trans d (Nat.dvd_mul_left _ k)) (Nat.dvd_mul_right _ _)
  have d := mem_factors ((mem p).mpr ⟨by omega,hp,by omega⟩)
  exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)

#print axioms OddCover.Recursion.extend_schedule
end OddCover.Recursion
