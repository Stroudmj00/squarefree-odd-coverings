import Audit.Splitting

/-! A common denominator turns the weighting of the free slices
into integer arithmetic. -/
namespace OddCover.Ledger
open OddCover.Anchor
set_option maxHeartbeats 700000

def common : Int := 72201776446800

def factor (p t x : Nat) : Int := common / (width p t x : Int)

noncomputable def child (p t : Nat) (o : Sample) (i : Nat) : Sample :=
  ⟨sliceRows o.rows p i, o.weight * factor p t (Uses p o.rows)⟩

noncomputable def freeList (p : Nat) (R : List Row) : List Nat :=
  if h : Uses p R ≤ p then
    Classical.choose (digit_list R p (leftOver p (Uses p R)) (by unfold leftOver;omega))
  else []

theorem free_spec (p : Nat) (R : List Row) :
    (freeList p R).Nodup ∧ (freeList p R).length = leftOver p (Uses p R) ∧
    Free R p (freeList p R) := by
  unfold freeList
  split
  · next h =>
    exact Classical.choose_spec (digit_list R p (leftOver p (Uses p R)) (by unfold leftOver;omega))
  · next h =>
    exact ⟨List.nodup_nil,by simp only [List.length_nil,leftOver];omega,by simp [Free]⟩

noncomputable def offspring (p t : Nat) (o : Sample) : List Sample :=
  (freeList p o.rows).map (child p t o)

theorem cap_slice {p m : Nat} (hp : IsOddPrime p) (R : List Row)
    (b : ∀ d, Uses d R ≤ m) {i : Nat} (hi : i < p) (d : Nat) :
    Uses d (sliceRows R p i) ≤ 2*m := by
  have linebound := line_budget R p d (is := [i]) (by simp)
  simp only [Rect.Mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at linebound
  have := slice_count hp R d i hi
  have a := b d
  have c := b (d*p)
  omega

theorem valid_child {p k m t : Nat} (hp : IsOddPrime p) {o : Sample} (v : Valid k m o)
    (positive : 0 ≤ factor p t (Uses p o.rows)) :
    ∀ u ∈ offspring p t o, Valid (k*p) (2*m) u := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  have free := (free_spec p o.rows).2.2
  obtain ⟨a,b⟩ := slice_cover hp v.tail v.cov free hi
  exact ⟨Int.mul_nonneg v.pos positive,a,b,cap_slice hp _ v.cap (free _ hi).1⟩

structure Split where
  left : Ray
  right : Ray
  tax : Nat → Int

def Split.Admits (s : Split) (m p t : Nat) (f : Ray) : Prop :=
  Good f ∧ ∀ x a b, x ≤ m → a ≤ m → b ≤ m →
    ((width p t x : Int)-1) * f.eval a + f.eval (a+b) ≤
    (width p t x : Int)*(s.left.eval a + s.right.eval b) + s.tax x

def branch (p : Nat) (s : Ray → Split) (z : Pick) : List Pick :=
  [((s z.1).left,z.2),((s z.1).right,z.2*p)]

theorem child_price {p k m t : Nat} (hp : IsOddPrime p) {o : Sample} (v : Valid k m o)
    (s : Ray → Split) (z : Pick) (ok : (s z.1).Admits m p t z.1) :
    let x := Uses p o.rows
    sum (freeList p o.rows) (fun i => val (child p t o i) z) ≤
      (width p t x : Int)*sum (branch p s z) (val o) + (s z.1).tax x := by
  let d := z.2
  let x := Uses p o.rows
  have ⟨nd,len,free⟩ := free_spec p o.rows
  have h := single_price hp free nd d ok.1.convex ok.1.mono (Nat.le_refl _) (Nat.le_refl _)
  have sub : (freeList p o.rows).length ≤ width p t x := by
    rw [len];unfold leftOver width x;omega
  have gap := Int.mul_le_mul_of_nonneg_right
    (show ((freeList p o.rows).length : Int)-1 ≤ (width p t x : Int)-1 by omega)
    (ok.1.pos (Uses d o.rows))
  have b := ok.2 x _ _ (v.cap p) (v.cap d) (v.cap (d*p))
  have claim := Int.le_trans h (Int.le_trans
    (Int.add_le_add_right gap (z.1.eval (Uses d o.rows+Uses (d*p) o.rows))) b)
  simp only [branch,cons,nil,Int.add_zero]
  exact claim

end OddCover.Ledger
