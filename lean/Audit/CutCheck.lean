import Audit.Knots

/-! A single long interval pass suffices for all five suffixes. -/
namespace OddCover.Cuts
open OddCover.Intervals OddCover.Recursion

def k7 : Nat := 100280245065
def k6 : Nat := 3234846615
def k5 : Nat := 111546435
def k4 : Nat := 4849845
def k3 : Nat := 255255

def advanceOne (p : Nat) (z : Table) := push mesh (2^20) scale p (threshold p) z

theorem advance_table (p : Nat) (ps : List Nat) :
    advanceOne p (runTable mesh 20 scale threshold ps) =
      runTable mesh 20 scale threshold (p::ps) := by
  simp [advanceOne,runTable,List.foldl_reverse]

def audit (ps : List Nat) : Bool :=
  let z7 := runTable mesh 20 scale threshold ps
  let z6 := advanceOne 31 z7
  let z5 := advanceOne 29 z6
  let z4 := advanceOne 23 z5
  let z3 := advanceOne 19 z4
  (ps.all fun p => decide (threshold p < p)) &&
    (agree z7 nodes7 && (agree z6 nodes6 && (agree z5 nodes5 &&
      (agree z4 nodes4 && agree z3 nodes3))))

structure Secure (k : Nat) (ps : List Nat) : Prop where
  valid : Schedule k 20 ps threshold
  free : ∀ q ∈ ps, q.Coprime k

theorem prepend {k p : Nat} {ps : List Nat} (hp : IsOddPrime p)
    (limit : p ≤ 2^20) (ok : threshold p < p) (cp : p.Coprime k)
    (h : Secure (k*p) ps) : Secure k (p::ps) := by
  have fresh : p ∉ ps := by
    intro mem
    have eq := (h.free _ mem).eq_one_of_dvd (Nat.dvd_mul_left p k)
    have := hp.1
    omega
  constructor
  · refine ⟨by decide,?_,List.nodup_cons.mpr ⟨fresh,h.valid.distinct⟩,?_,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|m
      · exact hp
      exact h.valid.primes q m
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|m
      · exact limit
      exact h.valid.limit q m
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|m
      · exact ok
      exact h.valid.thresholds q m
    · intro q hq cq bound
      by_cases eq : q = p
      · exact List.mem_cons.mpr (.inl eq)
      have pq : q.Coprime p := by
        rcases hq.2.2 _ (Nat.gcd_dvd_left q p) with g|g
        · exact Nat.coprime_iff_gcd_eq_one.mpr g
        have dv := Nat.gcd_dvd_right q p
        rw [g] at dv
        have e := hp.2.2 _ dv
        have := hq.1
        omega
      exact List.mem_cons.mpr (.inr (h.valid.complete q hq (cq.mul_right pq) bound))
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|m
    · exact cp
    exact (Nat.coprime_mul_iff_right.mp (h.free q m)).1

def Tables : Prop :=
  Data k3 nodes3 ∧ Data k4 nodes4 ∧ Data k5 nodes5 ∧ Data k6 nodes6 ∧ Data k7 nodes7

theorem audit_sound (h : audit (Sieve.schedule k7 20) = true) : Tables := by
  simp only [audit,Bool.and_eq_true,advance_table] at h
  obtain ⟨safe,a7,a6,a5,a4,a3⟩ := h
  have s7 : Secure k7 (Sieve.schedule k7 20) :=
    ⟨Sieve.sound (by decide) _ (fun _ hp => of_decide_eq_true
      (List.all_eq_true.mp safe _ hp)),fun _ hp => (Sieve.mem.mp hp).2.2⟩
  have s6 := prepend (k := k6) (p := 31) ((Sieve.prime_iff _).mp (by decide))
    (by decide) (by decide) (by decide) s7
  have s5 := prepend (k := k5) (p := 29) ((Sieve.prime_iff _).mp (by decide))
    (by decide) (by decide) (by decide) s6
  have s4 := prepend (k := k4) (p := 23) ((Sieve.prime_iff _).mp (by decide))
    (by decide) (by decide) (by decide) s5
  have s3 := prepend (k := k3) (p := 19) ((Sieve.prime_iff _).mp (by decide))
    (by decide) (by decide) (by decide) s4
  exact ⟨data_of_agree s3.valid a3,data_of_agree s4.valid a4,data_of_agree s5.valid a5,
    data_of_agree s6.valid a6,data_of_agree s7.valid a7⟩

#print axioms OddCover.Cuts.audit_sound
end OddCover.Cuts
