import Audit.Charges

/-! Price the actual covers on surviving points using the four candidate
multiplicities. All costs are integer-valued, with any common scale. -/
namespace OddCover.Anchor
open OddCover.Rect OddCover.Low

variable {R : List Row} {x y z : Nat}

def Window.cut (W : Window R x y z) (i j : Nat) : Bool := decide ((i,j) ∉ W.live)

theorem cost_grid (is js : List Nat) (g : Nat × Nat → Int) :
    Cost is (fun i => Cost js (fun j => g (i,j))) = Cost (grid is js) g := by
  induction is with
  | nil => simp [Cost,grid]
  | cons i is ih =>
    simp only [Cost,grid,List.flatMap_cons,List.map_cons,List.sum_cons,
      List.map_append,List.sum_append,List.map_map,Function.comp_def] at ih ⊢
    rw [ih]

theorem missing (gs ls : List (Nat × Nat)) :
    Cost gs (fun p => if decide (p ∉ ls) then 1 else 0) +
      ((gs.filter (fun p => decide (p ∈ ls))).length : Int) = gs.length := by
  induction gs with
  | nil => rfl
  | cons p gs ih =>
    unfold Cost at *
    by_cases h : p ∈ ls <;> simp [h] at ih ⊢ <;> omega

theorem Window.cuts (W : Window R x y z) : removed W.is W.js W.cut = (z : Int) := by
  let G := grid W.is W.js
  let L := G.filter (fun p => decide (p ∈ W.live))
  have nd : L.Nodup := List.Nodup.sublist List.filter_sublist (grid_distinct W.di W.dj)
  have le : L.length ≤ W.live.length := length_of_subset nd
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have ge : W.live.length ≤ L.length := length_of_subset W.du
    (fun p h => List.mem_filter.mpr ⟨(W.valid p h).1,decide_eq_true h⟩)
  have len : L.length = W.live.length := by omega
  have m := missing G W.live
  change Cost G (fun p => if decide (p ∉ W.live) then 1 else 0) + (L.length : Int) = G.length at m
  rw [len,show G.length = W.is.length * W.js.length from grid_size _ _,← W.nu] at m
  unfold removed
  have eq := cost_grid W.is W.js (fun p => if decide (p ∉ W.live) then 1 else 0)
  change _ = Cost G _ at eq
  change Cost W.is (fun i => Cost W.js (fun j => if decide ((i,j) ∉ W.live) then 1 else 0)) = _
  rw [eq]
  omega

theorem Window.cover (W : Window R x y z) (later : Later R) (cov : Covers R)
    {i j : Nat} (live : (i,j) ∈ W.live) :
    Stride.TailRows 15015 (suffixRows R i j) ∧ Covers (suffixRows R i j) :=
  ⟨Stride.restrict_tail 143 later _,Stride.restrict_cover 143 later (W.survives later cov live)⟩

theorem cost_mono {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x ≤ g x) :
    Cost xs f ≤ Cost xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    simp only [Cost,List.map_cons,List.sum_cons]
    exact Int.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

noncomputable def price (W : Window R x y z) (d : Nat) (f : Nat → Int) :=
  Cost W.is (fun i => Cost W.js (fun j =>
    if W.cut i j then 0 else f (Uses d (suffixRows R i j))))

def gross (a b : Nat) (f : Nat → Int) (A B C D : Nat) : Int :=
  let r := (a : Int)-1
  let s := (b : Int)-1
  4 * ((r*s-1) * f A + s * f (A+B) + r * f (A+C)) +
    f (4*A) + f (4*B) + f (4*C) + f (4*D)

theorem gross_mono {a b : Nat} (ha : 3 ≤ a) (hb : 5 ≤ b) {f : Nat → Int}
    (mono : ∀ i j, i ≤ j → f i ≤ f j)
    {A B C D U V S T : Nat} (au : A ≤ U) (bv : B ≤ V) (cs : C ≤ S) (dt : D ≤ T) :
    gross a b f A B C D ≤ gross a b f U V S T := by
  have ra : 0 ≤ (a : Int)-1 := by omega
  have rb : 0 ≤ (b : Int)-1 := by omega
  have prod : 0 ≤ ((a : Int)-1)*(b-1 : Int)-1 := by
    have h := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (b : Int)-1 by omega) ra
    rw [Int.mul_one] at h
    omega
  have aa := Int.mul_le_mul_of_nonneg_left (mono _ _ au) prod
  have bb := Int.mul_le_mul_of_nonneg_left (mono _ _ (Nat.add_le_add au bv)) rb
  have cc := Int.mul_le_mul_of_nonneg_left (mono _ _ (Nat.add_le_add au cs)) ra
  have da := mono (4*A) (4*U) (by omega)
  have db := mono (4*B) (4*V) (by omega)
  have dc := mono (4*C) (4*S) (by omega)
  have dd := mono (4*D) (4*T) (by omega)
  dsimp only [gross]
  omega

theorem window_price (W : Window R x y z) (hx : x ≤ 8) (hy : y ≤ 8) (hz : 1 ≤ z)
    (d : Nat) {f : Nat → Int} (hf : Convex f) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (pos : ∀ n, 1 ≤ n → 0 ≤ f n)
    {A B C D : Nat} (one : 1 ≤ A) (a : Uses d R ≤ A) (b : Uses (d*11) R ≤ B)
    (c : Uses (d*13) R ≤ C) (e : Uses (d*143) R ≤ D) :
    4 * price W d f ≤ gross (11-x) (13-y) f A B C D := by
  have li := W.ni
  have lj := W.nj
  have bound := anchor_bound hf mono W.is W.js (by omega) A (pos _ one)
    (line R 11 d) (line R 13 d) (dot R d) W.cut (by rw [W.cuts]; omega)
  refine Int.le_trans ?_ (Int.le_trans bound ?_)
  · apply Int.mul_le_mul_of_nonneg_left _ (by decide)
    apply cost_mono
    intro i hi
    apply cost_mono
    intro j hj
    split
    · exact Int.le_refl _
    · apply mono
      have h := suffix_count R d i j (W.fi i hi).1 (W.fj j hj).1
      unfold budget at h
      omega
  · rw [← li,← lj]
    exact gross_mono (by omega) (by omega) mono (Nat.le_refl A)
      (Nat.le_trans (line_budget R 11 d W.di) b)
      (Nat.le_trans (line_budget R 13 d W.dj) c)
      (Nat.le_trans (dot_budget R d W.di W.dj) e)

#print axioms OddCover.Anchor.window_price
end OddCover.Anchor
