import Audit.WidePairs
import Audit.Signs

/-! Excess above every integer threshold. The hinge at level 3 is
bounded by interpolation, and beyond 4 a positive hinge falls by at
least one at every step. -/
namespace OddCover.Wide
open OddCover.Grid OddCover.Signs OddCover.Compare OddCover.Recursion
set_option maxHeartbeats 800000

def H (S : List Cell) (s : Stencil) (a : Nat) := mass S fun x => load s x - a

theorem hzero (S : List Cell) (s : Stencil) : H S s 0 = S.length + H S s 1 := by
  have eq : (fun x => load s x - 0) = (fun x => 1 + (load s x - 1)) := by
    funext x;unfold load;omega
  unfold H;rw [eq,plus,const_one]

theorem hmid (S : List Cell) (s : Stencil) : H S s 3 + H S s 3 ≤ H S s 2 + H S s 4 := by
  unfold H
  rw [← plus,← plus]
  exact mono (fun _ _ => by omega)

theorem hdecrease (S : List Cell) (s : Stencil) (a : Nat) :
    H S s (a+1) ≤ H S s a - 1 := by
  unfold H mass
  induction S with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [List.map_cons,List.sum_cons];omega

theorem hlarge {S : List Cell} {s : Stencil} (h : H S s 4 ≤ 4) {a : Nat}
    (ha : 4 ≤ a) : H S s a ≤ 8-a := by
  induction ha with
  | refl => exact h
  | @step n _ ih => change H S s (n+1) ≤ 8-(n+1);have := hdecrease S s n;omega

theorem bounds {w a b c : Nat} (hw : Width w) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (u : Cell) (s : Stencil) (hy : s.one ∈ Wide.box w) :
    let S := live w a b c u
    7*w-7 ≤ S.length ∧ H S s 1 ≤ (if S.length = 7*w-7 then 7*w+12-min w 4 else 7*w+12) ∧
    H S s 2 ≤ (if S.length = 7*w-7 then 2*w+11 else 2*w+12) ∧
    H S s 3 ≤ (if S.length = 7*w-7 then w+7 else w+8) ∧ H S s 4 ≤ 4 := by
  let S := live w a b c u
  obtain ⟨len,a₀,a₁,a₂⟩ := single_mass hw ha hb hc u hy
  have sub : S.Sublist (Wide.box w) := live_sub _ _ _ _ _
  have nd := (box_distinct hw).sublist sub
  have b₀ := pair_mass hw sub s
  have b₁ := overlap_mass nd s
  have t := unit_point nd s.xyz
  have aux (i j : Nat) :
      H S s (1+i+j) ≤ mass S (fun x => R s.one x - i) +
          mass S (fun x => P s x - j) + mass S (T s.xyz) := by
    unfold H
    rw [← plus,← plus]
    apply mono
    intro x _
    unfold load
    omega
  have m := aux 0 0
  have n := aux 1 0
  have r := aux 2 1
  simp only [Nat.sub_zero,Nat.reduceAdd] at m n r
  change H S s 1 ≤ mass S (R s.one) + mass S (P s) + mass S (T s.xyz) at m
  change H S s 2 ≤ mass S (fun x => R s.one x - 1) + mass S (P s) + mass S (T s.xyz) at n
  have mid := hmid S s
  change 7*w-7 ≤ S.length ∧ H S s 1 ≤ _ ∧ H S s 2 ≤ _ ∧ H S s 3 ≤ _ ∧ H S s 4 ≤ 4
  have width : 3 ≤ w := by unfold Width at hw;omega
  by_cases eq : S.length = 7*w-7
  · simp only [S] at eq ⊢ m n r b₀ b₁ mid t
    simp only [eq,if_true] at a₀ a₁ ⊢
    omega
  · simp only [S] at eq ⊢ m n r b₀ b₁ mid t
    simp only [if_neg eq] at a₀ a₁ ⊢
    omega


def chooseCase (w : Nat) (short : Bool) : Case :=
  if w = 3 then (if short then .threeD else .three)
  else if w = 4 then (if short then .fourD else .four)
  else (if short then .wideD else .wide)

def bench (w n : Nat) : List Nat :=
  paddedList (chooseCase w (decide (n = 7*w-7))) (n-(7*w-6))

theorem padded_excess (c : Case) (e a : Nat) :
    excess (paddedList c e) a = e*(1-a) + excess (benchmarkList c) a := by
  simp only [paddedList,excess,List.map_append,List.map_replicate,List.sum_append,
    List.sum_replicate_nat]


def size (w : Nat) (short : Bool) := if short then 7*w-7 else 7*w-6

theorem baseline {w : Nat} (hw : Width w) (short : Bool) :
    let L := benchmarkList (chooseCase w short)
    L.length = size w short ∧ 8 ∈ L ∧
    excess L 0 = size w short + (if short then 7*w+12-min w 4 else 7*w+12) ∧
    excess L 1 = (if short then 7*w+12-min w 4 else 7*w+12) ∧
    excess L 2 = (if short then 2*w+11 else 2*w+12) ∧
    excess L 3 = (if short then w+7 else w+8) := by
  rcases hw with rfl|rfl|rfl <;> cases short <;> decide +kernel

theorem bench_profile {w n : Nat} (hw : Width w) (hn : 7*w-7 ≤ n) :
    (bench w n).length = n ∧ 8 ∈ bench w n ∧
    excess (bench w n) 0 = n + (if n = 7*w-7 then 7*w+12-min w 4 else 7*w+12) ∧
    excess (bench w n) 1 = (if n = 7*w-7 then 7*w+12-min w 4 else 7*w+12) ∧
    excess (bench w n) 2 = (if n = 7*w-7 then 2*w+11 else 2*w+12) ∧
    excess (bench w n) 3 = (if n = 7*w-7 then w+7 else w+8) := by
  have width : 3 ≤ w := by unfold Width at hw;omega
  obtain ⟨len,mem,z,o,t,h⟩ := baseline hw (decide (n = 7*w-7))
  simp only [bench,padded_excess]
  simp only [z,o,t,h,paddedList,List.length_append,List.length_replicate,
    len,List.mem_append,mem,Nat.reduceSub,Nat.mul_zero,Nat.mul_one,or_true,true_and,
    size,decide_eq_true_eq]
  split <;> omega

theorem dominate {w a b c : Nat} (hw : Width w) (ha : a < 2) (hb : b < 2) (hc : c < 2) (u : Cell)
    (s : Stencil) (hy : s.one ∈ Wide.box w) (m : Nat) :
    let S := live w a b c u
    H S s m ≤ excess (bench w S.length) m := by
  let S := live w a b c u
  obtain ⟨len,x,y,z,b4⟩ := bounds hw ha hb hc u s hy
  obtain ⟨_,mem,z₀,z₁,z₂,z₃⟩ := bench_profile hw len
  change H S s m ≤ excess (bench w S.length) m
  by_cases h : 4 ≤ m
  · apply Nat.le_trans (hlarge b4 h)
    exact within_sum _ _ (List.mem_map.mpr ⟨8,mem,rfl⟩)
  have q := hzero S s
  have opts : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases opts with rfl|rfl|rfl|rfl <;> simp only [S] at q ⊢ <;> omega

end OddCover.Wide
