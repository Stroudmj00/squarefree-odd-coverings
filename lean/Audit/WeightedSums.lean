import Audit.Frames

/-! Sum the pointwise estimates over a full frame of covers. -/
namespace OddCover.Search
open OddCover.Ledger OddCover.Anchor Weighted
set_option maxHeartbeats 750000

variable {q : List Vec} {x y : Vec}

theorem one_weight (F : Frame q x y) (w : Vec) :
    weight (eight.flatMap (oneAt F w)) = (oneDen x w : Int) := by
  unfold weight oneDen
  rw [of_flat,dot_sum]
  apply Ledger.congr
  intro i hi
  rw [oneAt,dif_pos hi,of_map,lane_vector _ hi]
  dsimp only
  rw [const,(F.win i hi).ni,Int.mul_comm]

theorem two_weight (F : Frame q x y) (w : Vec) :
    weight (eight.flatMap (twoAt F w)) + (Weighted.dot w F.z : Int) = (twoDen x y w : Int) := by
  unfold weight twoDen
  rw [of_flat,dot_sum,dot_sum,← plus]
  apply Ledger.congr
  intro i hi
  rw [twoAt,dif_pos hi,of_map,lane_vector _ hi]
  dsimp only
  rw [const,Int.mul_comm _ (lane w i : Int),← Int.mul_add,← Int.natCast_add,count_points]

theorem one_charge (F : Frame q x y) (w : Vec) {f : Ray} (good : Good f) (d : Nat) :
    4*score (eight.flatMap (oneAt F w)) (f,d) ≤
      (maximum (oneCoeff x w) (prepare q (values f)) : Int) := by
  obtain ⟨a,ha,la⟩ := F.capacity d
  obtain ⟨b,hb,lb⟩ := F.capacity (d*11)
  apply Int.le_trans _ (revenue good F.small (oneCoeff x w) ha hb ha ha)
  unfold score
  rw [of_flat,← mul]
  apply mono
  intro i hi
  let W := F.win i hi
  rw [← one_eq (F.small _ F.mx) w f a b hi,oneAt,dif_pos hi,of_map]
  have bound := single_price prime_eleven W.fi W.di d good.convex good.mono
    (la _ hi) (lb _ hi)
  rw [W.ni] at bound
  have h := Int.mul_le_mul_of_nonneg_left bound (show 0 ≤ 4*(lane w i : Int) by omega)
  change 4*sum W.is (fun j => (lane w i : Int)*f.eval (Uses d (sliceRows (F.rows i) 11 j))) ≤ _
  rw [mul,← Int.mul_assoc]
  exact h

theorem two_charge (F : Frame q x y) (w : Vec) {f : Ray} (good : Good f) (d : Nat) :
    4*score (eight.flatMap (twoAt F w)) (f,d) ≤
      (maximum (twoCoeff x y w) (prepare q (values f)) : Int) := by
  obtain ⟨a,ha,la⟩ := F.capacity d
  obtain ⟨b,hb,lb⟩ := F.capacity (d*11)
  obtain ⟨c,hc,lc⟩ := F.capacity (d*13)
  obtain ⟨e,he,le⟩ := F.capacity (d*143)
  apply Int.le_trans _ (revenue good F.small (twoCoeff x y w) ha hb hc he)
  unfold score
  rw [of_flat,← mul]
  apply mono
  intro i hi
  let W := F.win i hi
  rw [← two_eq (F.small _ F.mx) (F.small _ F.my) w f a b c e hi,twoAt,dif_pos hi,of_map]
  have bound := window_price W (F.small _ F.mx i hi) (F.small _ F.my i hi)
    (F.positive _ F.mz i hi) d good.convex good.mono (fun n _ => good.pos n)
    (F.positive a ha i hi) (la i hi) (lb i hi) (lc i hi) (le i hi)
  have h := Int.mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg (lane w i))
  change 4*sum (points W) (fun u => (lane w i : Int)*
    f.eval (Uses d (suffixRows (F.rows i) u.1 u.2))) ≤ _
  rw [mul,price_points,Int.mul_left_comm]
  exact h

theorem total_eq (q : List Vec) (T : Book) (c : Coeff) :
    (total c (prices q T).curves : Int) =
      sum T.rays (fun f => (maximum c (prepare q (values f)) : Int)) := by
  unfold total prices
  dsimp only
  rw [List.map_map]
  induction T.rays with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,List.sum_cons,Int.natCast_add,ih,cons]
    rfl

theorem whole {k m : Nat} {O : List Sample} {T : Book} (t : Cuts.Certified k m T)
    (ok : ∀ o ∈ O, Valid k m o) (q : List Vec) (c : Coeff)
    (pay : ∀ f, Good f → ∀ d, 4*score O (f,d) ≤ (maximum c (prepare q (values f)) : Int)) :
    4*(T.scale-T.base)*weight O ≤ (total c (prices q T).curves : Int) := by
  obtain ⟨Z,shape,h⟩ := t.law O ok
  rw [Int.mul_assoc,total_eq,← shape,of_map]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left h (by decide))
  rw [← mul]
  apply mono
  intro z hz
  have mem := List.mem_map_of_mem (f := Prod.fst) hz
  rw [shape] at mem
  exact pay _ (t.good _ mem) _

end OddCover.Search
