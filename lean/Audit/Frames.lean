import Audit.Revenue

/-! A frame records the eight weighted positions. Several positions
may name the same cell. Every later label has a single simultaneous
dominating vector for the whole frame. -/
namespace OddCover.Search
open OddCover.Ledger OddCover.Anchor OddCover.Low Weighted
set_option maxHeartbeats 750000

structure Frame (q : List Vec) (x y : Vec) where
  z : Vec
  rows : Nat → List OddCover.Row
  win : ∀ i, i ∈ eight → Window (rows i) (lane x i) (lane y i) (lane z i)
  mx : x ∈ q
  my : y ∈ q
  mz : z ∈ q
  small : ∀ v ∈ q, Small v
  positive : ∀ v ∈ q, ∀ i ∈ eight, 1 ≤ lane v i
  later : ∀ i ∈ eight, Later (rows i)
  covers : ∀ i ∈ eight, Covers (rows i)
  capacity : ∀ d, ∃ a ∈ q, ∀ i ∈ eight, Uses d (rows i) ≤ lane a i

variable {q : List Vec} {x y : Vec}

theorem Frame.cap (F : Frame q x y) {i : Nat} (hi : i ∈ eight) (d : Nat) :
    Uses d (F.rows i) ≤ 8 := by
  obtain ⟨a,ha,h⟩ := F.capacity d
  exact Nat.le_trans (h _ hi) (F.small a ha i hi)

theorem cap_pair {R : List OddCover.Row} (localCap : ∀ d, Uses d R ≤ 8)
    {i j : Nat} (hi : i < 11) (hj : j < 13) (d : Nat) :
    Uses d (suffixRows R i j) ≤ 32 := by
  have a := line_budget R 11 d (is := [i]) (by simp)
  have b := line_budget R 13 d (is := [j]) (by simp)
  have c := dot_budget R d (is := [i]) (js := [j]) (by simp) (by simp)
  simp only [Rect.Mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at a b c
  have h := suffix_count R d i j hi hj
  have := localCap d
  have := localCap (d*11)
  have := localCap (d*13)
  have := localCap (d*143)
  unfold budget at h
  omega

variable {R : List OddCover.Row} {u v z : Nat}

def points (W : Window R u v z) :=
  (grid W.is W.js).filter (fun p => decide (p ∈ W.live))

theorem count_points (W : Window R u v z) :
    (points W).length + z = (11-u)*(13-v) := by
  have nd := List.Nodup.sublist (show (points W).Sublist (grid W.is W.js)
    from List.filter_sublist) (grid_distinct W.di W.dj)
  have a : (points W).length ≤ W.live.length := length_of_subset nd
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have b : W.live.length ≤ (points W).length := length_of_subset W.du
    (fun p h => List.mem_filter.mpr ⟨(W.valid p h).1,decide_eq_true h⟩)
  rw [Nat.le_antisymm a b,W.nu,W.ni,W.nj]

theorem price_points (W : Window R u v z) (d : Nat) (f : Nat → Int) :
    sum (points W) (fun a => f (Uses d (suffixRows R a.1 a.2))) = price W d f := by
  let cost (a : Nat × Nat) := f (Uses d (suffixRows R a.1 a.2))
  have eq (xs : List (Nat × Nat)) :
      sum (xs.filter fun a => decide (a ∈ W.live)) cost =
        sum xs (fun a => if W.cut a.1 a.2 then 0 else cost a) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases h : a ∈ W.live <;> simp [Window.cut,h] at ih ⊢ <;> exact ih
  have gridSum := cost_grid W.is W.js (fun a => if W.cut a.1 a.2 then 0 else cost a)
  exact (eq _).trans gridSum.symm

noncomputable def oneAt (F : Frame q x y) (w : Vec) (i : Nat) : List Sample :=
  if hi : i ∈ eight then
    (F.win i hi).is.map fun j => ⟨sliceRows (F.rows i) 11 j,lane w i⟩
  else []

noncomputable def twoAt (F : Frame q x y) (w : Vec) (i : Nat) : List Sample :=
  if hi : i ∈ eight then
    (points (F.win i hi)).map fun a => ⟨suffixRows (F.rows i) a.1 a.2,lane w i⟩
  else []

theorem one_valid (F : Frame q x y) (w : Vec) :
    ∀ o ∈ eight.flatMap (oneAt F w), Valid 1155 16 o := by
  intro o ho
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp ho
  rw [oneAt,dif_pos hi] at mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have free := (F.win _ hi).fi
  obtain ⟨a,b⟩ := slice_cover prime_eleven (F.later _ hi) (F.covers _ hi) free hj
  exact ⟨Int.natCast_nonneg _,a,b,cap_slice prime_eleven _ (F.cap hi) (free _ hj).1⟩

theorem two_valid (F : Frame q x y) (w : Vec) :
    ∀ o ∈ eight.flatMap (twoAt F w), Valid 15015 32 o := by
  intro o ho
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp ho
  rw [twoAt,dif_pos hi] at mem
  obtain ⟨⟨j,k⟩,hjk,rfl⟩ := List.mem_map.mp mem
  obtain ⟨g,live⟩ := List.mem_filter.mp hjk
  let W := F.win _ hi
  obtain ⟨jok,kok⟩ := in_grid.mp g
  obtain ⟨a,b⟩ := W.cover (i := j) (j := k) (F.later _ hi) (F.covers _ hi) (of_decide_eq_true live)
  exact ⟨Int.natCast_nonneg _,a,b,cap_pair (F.cap hi) (W.fi _ jok).1 (W.fj _ kok).1⟩

end OddCover.Search
