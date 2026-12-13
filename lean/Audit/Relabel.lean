import Audit.Masks

/-! Relabel the eight low divisors together with the cell coordinates.
A swap of the first and last axes interchanges 3 with 7 and 15 with 35. -/
namespace OddCover.Low
open OddCover.Grid

def relabel (swap : Bool) (e : Nat) : Nat :=
  if swap then match e with
    | 3 => 7
    | 7 => 3
    | 15 => 35
    | 35 => 15
    | n => n
  else e

theorem perm_divisors (b : Bool) : (divisors.map (relabel b)).Perm divisors := by
  cases b <;> decide +kernel

theorem relabel_spec {e : Nat} (he : e ∈ divisors) :
    (3 ∣ relabel true e ↔ 7 ∣ e) ∧ (5 ∣ relabel true e ↔ 5 ∣ e) ∧
    (7 ∣ relabel true e ↔ 3 ∣ e) := by
  simp [divisors] at he
  rcases he with h|h|h|h|h|h|h|h <;> subst e <;> decide

theorem j_inj {l : List Nat} (p : l.Perm [0,1,2,3]) {a b : Nat} (ha : a < 4)
    (hb : b < 4) (eq : l.getD a 4 = l.getD b 4) : a = b := by
  have nd := p.nodup_iff.mpr (by decide)
  have len : l.length = 4 := p.length_eq
  have aa : a < l.length := by omega
  have bb : b < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem aa, List.getElem?_eq_getElem bb] at eq
  change l[a] = l[b] at eq
  have dist := List.pairwise_iff_getElem.mp nd
  by_cases lt : a < b
  · exact False.elim (dist a b aa bb lt eq)
  by_cases gt : b < a
  · exact False.elim (dist b a bb aa gt eq.symm)
  omega

theorem flip_inj (b : Bool) {a c : Nat} (ha : a < 2) (hc : c < 2)
    (eq : (if b then 1-a else a) = (if b then 1-c else c)) : a = c := by
  cases b <;> simp at eq <;> omega

def shared (e : Nat) (x y : Cell) : Prop :=
  (3 ∣ e → x.i = y.i) ∧ (5 ∣ e → x.j = y.j) ∧ (7 ∣ e → x.k = y.k)

instance (e : Nat) (x y : Cell) : Decidable (shared e x y) := by
  unfold shared
  infer_instance

theorem shared_image {w : Witness} (p : w.perm.Perm [0,1,2,3]) {e : Nat} (he : e ∈ divisors)
    {x y : Cell} (hx : x ∈ box) (hy : y ∈ box)
    (h : shared (relabel w.swap e) (image w x) (image w y)) : shared e x y := by
  obtain ⟨xi,xj,xk⟩ := box_bounds hx
  obtain ⟨yi,yj,yk⟩ := box_bounds hy
  obtain ⟨hi,hj,hk⟩ := h
  unfold image at hi hj hk
  cases sw : w.swap with
  | false =>
    simp only [sw, Bool.false_eq_true, ↓reduceIte] at hi hj hk
    exact ⟨fun d => flip_inj _ xi yi (hi d), fun d => j_inj p xj yj (hj d),
      fun d => flip_inj _ xk yk (hk d)⟩
  | true =>
    simp only [sw, ↓reduceIte] at hi hj hk
    obtain ⟨a,b,c⟩ := relabel_spec he
    exact ⟨fun d => flip_inj _ xi yi (hk (c.mpr d)), fun d => j_inj p xj yj (hj (b.mpr d)),
      fun d => flip_inj _ xk yk (hi (a.mpr d))⟩

variable {C : List Row}
theorem mask_shared {F : Axes C} {d e : Nat} {x y : Cell} (hx : x ∈ box)
    (hy : y ∈ box) (mx : mask F d e x = true) (my : mask F d e y = true) :
    shared e x y := by
  obtain ⟨xi,xj,xk⟩ := box_bounds hx
  obtain ⟨yi,yj,yk⟩ := box_bounds hy
  unfold mask at mx my
  obtain ⟨a,b,c⟩ := of_decide_eq_true mx
  obtain ⟨a',b',c'⟩ := of_decide_eq_true my
  exact ⟨fun h => F.left.inj _ _ xi yi ((a h).trans (a' h).symm),
    fun h => F.middle.inj _ _ xj yj ((b h).trans (b' h).symm),
    fun h => F.right.inj _ _ xk yk ((c h).trans (c' h).symm)⟩

def matchesMask (F : Axes C) (w : Witness) (d : Nat) (x : Cell) (e : Nat) :=
  mask F d (relabel w.swap e) (image w x)

theorem relabeled_count (F : Axes C) (w : Witness) (d : Nat) (x : Cell) :
    (divisors.filter (matchesMask F w d x)).length = capacity F d (image w x) := by
  have eq := ((perm_divisors w.swap).filter (fun e => mask F d e (image w x))).length_eq
  rw [List.filter_map, List.length_map] at eq
  exact eq
end OddCover.Low
