import Audit.WeightedSums

/-! Strict signs exclude the corresponding frame. The price checks
cover every cut the witness selector can use. -/
namespace OddCover.Search
open OddCover.Ledger Weighted
set_option maxHeartbeats 700000
variable {q : List Vec} {x y : Vec} {T : Book}

theorem high_ge (w : Vec) {z : Vec} (mem : z ∈ q) : Weighted.dot w z ≤ high w q := by
  have aux (xs : List Vec) (b : Nat) :
      b ≤ xs.foldl (fun v u => max v (Weighted.dot w u)) b ∧
      ∀ r ∈ xs, Weighted.dot w r ≤ xs.foldl (fun v u => max v (Weighted.dot w u)) b := by
    induction xs generalizing b with
    | nil => simp
    | cons a xs ih =>
      have ⟨s,t⟩ := ih (max b (Weighted.dot w a))
      rw [List.foldl_cons]
      refine ⟨by omega,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|h
      · omega
      exact t _ h
  exact (aux q 0).2 z mem

theorem gap_eq {k m : Nat} (h : Cuts.Certified k m T) :
    ((prices q T).gap : Int) = T.scale-T.base :=
  Int.toNat_of_nonneg (Int.sub_nonneg.mpr h.cap)

theorem no_single (F : Frame q x y) (w : Vec) (good : Cuts.Certified 1155 16 T)
    (check : single (prices q T) x w = true) : False := by
  have upper := Int.ofNat_lt.mpr (of_decide_eq_true check)
  rw [Int.natCast_mul,Int.natCast_mul,gap_eq good] at upper
  have lower := whole good (one_valid F w) q (oneCoeff x w)
    (fun _ gf d => one_charge F w gf d)
  rw [one_weight] at lower
  exact Int.not_lt.mpr lower upper

theorem no_pair (F : Frame q x y) (w : Vec) (good : Cuts.Certified 15015 32 T)
    (check : paired (prices q T) q x y w = true) : False := by
  have upper := Int.ofNat_lt.mpr (of_decide_eq_true check)
  simp only [Int.natCast_mul,Int.natCast_add,gap_eq good] at upper
  have lower := whole good (two_valid F w) q (twoCoeff x y w)
    (fun _ gf d => two_charge F w gf d)
  have top := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (high_ge w F.mz))
    (show 0 ≤ 4*(T.scale-T.base) from Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr good.cap))
  have result := Int.add_le_add lower top
  rw [← Int.mul_add,two_weight] at result
  exact Int.not_lt.mpr result upper

theorem selectedOne (H : Cuts.Books) (q : List Vec) (n : Nat) :
    ∃ T, Cuts.Certified 1155 16 T ∧ pickOne (registry q) n = prices q T := by
  unfold pickOne
  split
  · exact ⟨_,H.2.1,rfl⟩
  · exact ⟨_,H.1,rfl⟩

theorem selectedTwo (H : Cuts.Books) (q : List Vec) (n : Nat) :
    ∃ T, Cuts.Certified 15015 32 T ∧ pickTwo (registry q) n = prices q T := by
  unfold pickTwo
  split
  · exact ⟨_,H.2.2.2.2,rfl⟩
  split
  · exact ⟨_,H.2.2.2.1,rfl⟩
  · exact ⟨_,H.2.2.1,rfl⟩

theorem no_frame {sym : Bool} {rs : List Record} (H : Cuts.Books) (F : Frame q x y)
    (h : verify (registry q) q sym rs = true)
    (prim : primary sym x = true) (need : required sym x y = true) : False := by
  have a := List.all_eq_true.mp h x F.mx
  rw [verifyX,if_pos prim] at a
  split at a
  · contradiction
  · next r _ =>
    unfold checkRecord at a
    split at a
    · have b := List.all_eq_true.mp a y F.my
      simp only [if_pos need] at b
      obtain ⟨T,good,eq⟩ := selectedTwo H q (witness r x y).1
      rw [eq] at b
      exact no_pair F _ good b
    · obtain ⟨T,good,eq⟩ := selectedOne H q r.main.cut
      rw [eq] at a
      exact no_single F _ good a

#print axioms OddCover.Search.no_frame
end OddCover.Search
