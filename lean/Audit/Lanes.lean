import Audit.Search
import Audit.WeightedBounds

/-! Interpret the compiled eight-coordinate calculation as sums of
the very same prices used by the mathematical reduction. -/
namespace OddCover.Search
open OddCover.Ledger Weighted
set_option maxHeartbeats 700000

def eight : List Nat := List.range 8
theorem lanes : eight = [0,1,2,3,4,5,6,7] := by decide +kernel

theorem lane_vector (f : Nat → Nat) {i : Nat} (hi : i ∈ eight) :
    lane (vector f) i = f i := by
  rw [lanes] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem dot_sum (a b : Vec) :
    (dot a b : Int) = sum eight (fun i => (lane a i : Int)*lane b i) := by
  simp only [dot,lanes,cons,nil,lane,Int.natCast_add,Int.natCast_mul]
  omega

theorem joint_sum (w : Vec) (f : Array Nat) (a b : Vec) :
    (joint w f a b : Int) =
      sum eight (fun i => (lane w i : Int)*(f.getD (lane a i+lane b i) 0 : Int)) := by
  simp only [joint,lanes,cons,nil,lane,Int.natCast_add,Int.natCast_mul]
  omega

def Small (a : Vec) : Prop := ∀ i ∈ eight, lane a i ≤ 8

theorem read_price {f : Ray} (g : Good f) {n : Nat} (hn : n ≤ 32) :
    ((values f).getD n 0 : Int) = f.eval n := by
  have l : n < 33 := by omega
  simp [values,Array.getD,l,Int.toNat_of_nonneg (g.pos n)]

def times (w : Vec) (f : Ray) (a : Nat → Nat) : Int :=
  sum eight (fun i => (lane w i : Int)*f.eval (a i))

theorem times_eq {f : Ray} (g : Good f) (w : Vec) (a : Nat → Nat)
    (bound : ∀ i ∈ eight, a i ≤ 32) :
    (dot w (vector (fun i => (values f).getD (a i) 0)) : Int) = times w f a := by
  rw [dot_sum]
  apply Ledger.congr
  intro i hi
  rw [lane_vector _ hi,read_price g (bound _ hi)]

theorem joint_eq {f : Ray} (g : Good f) (w : Vec) {a b : Vec} (ha : Small a) (hb : Small b) :
    (joint w (values f) a b : Int) = times w f (fun i => lane a i + lane b i) := by
  rw [joint_sum]
  apply Ledger.congr
  intro i hi
  rw [read_price g (by have := ha _ hi;have := hb _ hi;omega)]

theorem pair_le {f : Ray} (g : Good f) (w : Vec) {a b : Vec} (ha : Small a) (hb : Small b) :
    2*joint w (values f) a b ≤
      dot w (entry (values f) a).f2 + dot w (entry (values f) b).f2 := by
  apply Int.ofNat_le.mp
  dsimp only [entry]
  rw [Int.natCast_mul,Int.natCast_add,joint_eq g w ha hb,
    times_eq g _ _ (fun i hi => by have := ha i hi;omega),
    times_eq g _ _ (fun i hi => by have := hb i hi;omega)]
  unfold times
  rw [← mul,← plus]
  apply mono
  intro i _
  have h := Int.mul_le_mul_of_nonneg_left (Rect.midpoint g.convex (lane a i) (lane b i))
    (show 0 ≤ (lane w i : Int) by omega)
  rw [Int.mul_add,Int.mul_left_comm] at h
  exact h

theorem safe {f : Ray} (g : Good f) {q : List Vec} (small : ∀ v ∈ q, Small v) (c : Coeff) :
    Safe (values f) c (scan c (q.map (entry (values f))) empty) := by
  have locate (z : Weighted.Row) (h : z ∈ (scan c (q.map (entry (values f))) empty).rows) :
      ∃ a ∈ q, z = row c (entry (values f) a) := by
    rcases (scan_has _ _ _ _).mp h with h|⟨e,mem,rfl⟩
    · contradiction
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact ⟨a,ha,rfl⟩
  intro z hz u hu
  obtain ⟨a,ha,rfl⟩ := locate z hz
  obtain ⟨b,hb,rfl⟩ := locate u hu
  exact ⟨Nat.add_le_add_right (pair_le g c.y (small a ha) (small b hb)) _,
    Nat.add_le_add_right (pair_le g c.z (small a ha) (small b hb)) _⟩

end OddCover.Search
