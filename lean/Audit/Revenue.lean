import Audit.Lanes

/-! The mixed terms at a fixed choice of A, B, C, D are bounded by
the output of the compiled maximum. No independence between the two
occurrences of A is assumed. -/
namespace OddCover.Search
open OddCover.Ledger Weighted
set_option maxHeartbeats 900000

def income (c : Coeff) (f : Ray) (a b g d : Vec) (i : Nat) : Int :=
  (lane c.x i : Int)*f.eval (lane a i) + (lane c.w i : Int)*f.eval (4*lane a i) +
  (2*((lane c.y i : Int)*f.eval (lane a i+lane b i)) + (lane c.w i : Int)*f.eval (4*lane b i)) +
  (2*((lane c.z i : Int)*f.eval (lane a i+lane g i)) + (lane c.w i : Int)*f.eval (4*lane g i)) +
  (lane c.w i : Int)*f.eval (4*lane d i)

theorem term_eq {f : Ray} (gf : Good f) (c : Coeff) {a b g d : Vec}
    (ha : Small a) (hb : Small b) (hg : Small g) (hd : Small d) :
    let r := fun v => row c (entry (values f) v)
    ((target (values f) c (r a) (r b) (r g) + (r d).u : Nat) : Int) =
      sum eight (income c f a b g d) := by
  dsimp only [target,pairTerm,row,entry]
  simp only [Int.natCast_add,Int.natCast_mul]
  rw [times_eq gf c.x _ (fun i hi => by have := ha i hi;omega),
      times_eq gf c.w _ (fun i hi => by have := ha i hi;omega),
      joint_eq gf _ ha hb,times_eq gf c.w _ (fun i hi => by have := hb i hi;omega),
      joint_eq gf _ ha hg,times_eq gf c.w _ (fun i hi => by have := hg i hi;omega),
      times_eq gf c.w _ (fun i hi => by have := hd i hi;omega)]
  unfold income times
  rw [plus,plus,plus,plus,plus,plus,mul,mul]
  rfl

theorem revenue {f : Ray} (gf : Good f) {q : List Vec} (small : ∀ v ∈ q, Small v)
    (c : Coeff) {a b g d : Vec} (ha : a ∈ q) (hb : b ∈ q) (hg : g ∈ q) (hd : d ∈ q) :
    sum eight (income c f a b g d) ≤ (maximum c (prepare q (values f)) : Int) := by
  have mem (v : Vec) (h : v ∈ q) : entry (values f) v ∈ (prepare q (values f)).data :=
    List.mem_map_of_mem h
  have h := maximum_bound (z := prepare q (values f)) (safe gf small c)
    (mem a ha) (mem b hb) (mem g hg) (mem d hd)
  rw [← term_eq gf c (small _ ha) (small _ hb) (small _ hg) (small _ hd)]
  exact Int.ofNat_le.mpr h

def onePay (x w : Vec) (f : Ray) (a b : Vec) (i : Nat) : Int :=
  4*(lane w i : Int)*((((11-lane x i : Nat) : Int)-1)*f.eval (lane a i) +
    f.eval (lane a i+lane b i))

def twoPay (x y w : Vec) (f : Ray) (a b g d : Vec) (i : Nat) : Int :=
  (lane w i : Int) * Anchor.gross (11-lane x i) (13-lane y i)
    f.eval (lane a i) (lane b i) (lane g i) (lane d i)

theorem one_eq {x : Vec} (sx : Small x) (w : Vec) (f : Ray) (a b : Vec)
    {i : Nat} (hi : i ∈ eight) :
    onePay x w f a b i = income (oneCoeff x w) f a b a a i := by
  have h := sx _ hi
  dsimp only [onePay,income,oneCoeff]
  simp only [lane_vector _ hi,Int.natCast_zero,Int.natCast_mul,
    Int.ofNat_sub (show lane x i ≤ 10 by omega),Int.ofNat_sub (show lane x i ≤ 11 by omega)]
  grind only

theorem two_eq {x y : Vec} (sx : Small x) (sy : Small y) (w : Vec) (f : Ray)
    (a b g d : Vec) {i : Nat} (hi : i ∈ eight) :
    twoPay x y w f a b g d i = income (twoCoeff x y w) f a b g d i := by
  have h := sx _ hi
  have j := sy _ hi
  have product : 1 ≤ (10-lane x i)*(12-lane y i) :=
    Nat.mul_pos (by omega) (by omega)
  dsimp only [twoPay,Anchor.gross,income,twoCoeff]
  simp only [lane_vector _ hi,Int.ofNat_sub product,Int.natCast_mul,
    Int.ofNat_sub (show lane x i ≤ 10 by omega),Int.ofNat_sub (show lane x i ≤ 11 by omega),
    Int.ofNat_sub (show lane y i ≤ 12 by omega),Int.ofNat_sub (show lane y i ≤ 13 by omega)]
  grind only

end OddCover.Search
