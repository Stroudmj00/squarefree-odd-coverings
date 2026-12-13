import Audit.Pricing

/-! A single prime can be removed at any point of the finite recursion.
The specialization at 11 gives the geometric part of (II.4). -/
namespace OddCover.Anchor
open OddCover.Rect OddCover.Low

noncomputable def sliceRows (R : List Row) (p i : Nat) :=
  Stride.restrictTo p R (i : Int)

variable {p k : Nat} {R : List Row} {is : List Nat}

theorem slice_cover (prime : IsOddPrime p) (later : Stride.TailRows k R)
    (cov : Covers R) (free : Free R p is) {i : Nat} (hi : i ∈ is) :
    Stride.TailRows (k*p) (sliceRows R p i) ∧ Covers (sliceRows R p i) := by
  have hp := prime.1
  letI : NeZero p := ⟨by omega⟩
  refine ⟨Stride.restrict_tail p later _,Stride.restrict_cover p later ?_⟩
  intro t
  obtain ⟨r,hr,hit⟩ := cov ((i : Int) + (p : Int)*t)
  refine ⟨r,hr,?_,hit⟩
  intro hd
  have gt := (later r hr).1
  have eq : r.modulus = p := (prime.2.2 _ hd).resolve_left (by omega)
  have dig := digit_of_hit hit (show p ∣ r.modulus by rw [eq]; exact Nat.dvd_refl _)
  rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega)
    (by exact Int.ofNat_lt.mpr (free _ hi).1)] at dig
  exact (free i hi).2 r hr eq (Int.natCast_inj.mp dig)

theorem slice_count (prime : IsOddPrime p) (R : List Row) (d i : Nat) (hi : i < p) :
    Uses d (sliceRows R p i) ≤ Uses d R + line R p d i := by
  classical
  induction R with
  | nil => simp [Uses,sliceRows,Stride.restrictTo,Stride.active]
  | cons r R ih =>
    rw [line_cons]
    have h : Uses d (r::R) = Uses d R + (if r.modulus = d then 1 else 0) := by
      simp [Uses,List.count_cons]
    rw [h]
    unfold sliceRows Stride.restrictTo Stride.active at ih ⊢
    rw [List.filter_cons]
    split
    · next rd =>
      have hitRow : Stride.Ready p i r := of_decide_eq_true rd
      rw [List.map_cons,show Uses d (Stride.restrictRow p i r ::
          ((R.filter fun u => decide (Stride.Ready p i u)).map (Stride.restrictRow p i))) =
          Uses d (sliceRows R p i) + (if Stride.high p r.modulus = d then 1 else 0) by
            simp [Uses,sliceRows,Stride.restrictTo,Stride.active,List.count_cons,Stride.restrictRow]]
      change Uses d (sliceRows R p i) ≤ _ at ih
      by_cases eq : Stride.high p r.modulus = d
      · rw [if_pos eq]
        have prod := Stride.factor p r.modulus
        rw [eq] at prod
        rcases prime.2.2 _ (Stride.part_dvd p r.modulus) with k|k
        · rw [k,Nat.mul_one] at prod
          rw [if_pos prod.symm]
          omega
        · rw [k] at prod
          obtain ⟨t,hit⟩ := hitRow.2
          have dvd : p ∣ r.modulus := prod ▸ Nat.dvd_mul_left _ _
          have dig := digit_of_hit hit dvd
          rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega)
            (Int.ofNat_lt.mpr hi)] at dig
          rw [if_pos (And.intro prod.symm (Int.natCast_inj.mp dig).symm)]
          omega
      · rw [if_neg eq]; omega
    omega

theorem single_price (prime : IsOddPrime p) (free : Free R p is) (nd : is.Nodup)
    (d : Nat) {f : Nat → Int} (hf : Convex f) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    {A B : Nat} (a : Uses d R ≤ A) (b : Uses (d*p) R ≤ B) :
    Cost is (fun i => f (Uses d (sliceRows R p i))) ≤
      ((is.length : Int)-1) * f A + f (A+B) := by
  refine Int.le_trans ?_ (Int.le_trans (compress hf is A (line R p d)) ?_)
  · apply cost_mono
    intro i hi
    exact mono _ _ (Nat.le_trans (slice_count prime R d i (free _ hi).1)
      (Nat.add_le_add_right a _))
  exact Int.add_le_add_left (mono _ _ (Nat.add_le_add_left
    (Nat.le_trans (line_budget R p d nd) b) A)) _

theorem prime_eleven : IsOddPrime 11 := by
  have tab : (List.range 12).all (fun n => decide (n ∣ 11 → n = 1 ∨ n = 11)) = true :=
    by decide +kernel
  refine ⟨by decide,by decide,?_⟩
  intro n hd
  have := Nat.le_of_dvd (by decide : 0 < 11) hd
  exact (of_decide_eq_true (List.all_eq_true.mp tab n (List.mem_range.mpr (by omega)))) hd
end OddCover.Anchor
