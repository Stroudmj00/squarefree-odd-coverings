import Audit.PriceBook

/-! Exact rational interpolation and the residual after crossing
a knot. This argument works for every physical label separately. -/
namespace OddCover.Cuts
open OddCover.Fees
set_option maxHeartbeats 700000

def span (x y : Nat) : Rat := ((y-x : Nat) : Rat)
def slope (g : Nat → Rat) (x y : Nat) := (g y - g x) / span x y
def inc (g : Nat → Rat) (i : Nat) := g (i+1) - g i

theorem span_pos {x y : Nat} (h : x < y) : 0 < span x y :=
  Rat.natCast_pos.mpr (by omega)

theorem span_add {x y z : Nat} (h : x ≤ y) (k : y ≤ z) :
    span x z = span x y + span y z := by
  unfold span
  rw [← Rat.natCast_add,show y-x+(z-y)=z-x by omega]

theorem slope_mul (g : Nat → Rat) {x y : Nat} (h : x < y) :
    slope g x y * span x y = g y - g x :=
  Rat.div_mul_cancel (Rat.ne_of_gt (span_pos h))

theorem bound_steps {g : Nat → Rat} (cv : ConvexPrice g) {x y : Nat} (le : x ≤ y) :
    inc g x * span x y ≤ g y - g x ∧ g y - g x ≤ inc g y * span x y := by
  induction le with
  | refl => simp [span,Rat.mul_zero,Rat.sub_self]
  | @step y le ih =>
    change x ≤ y at le
    have a := cv.inc x y le
    have b := cv.inc y (y+1) (Nat.le_succ _)
    have s := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ span x y from Rat.natCast_nonneg)
    change inc g x ≤ inc g y at a
    change inc g y ≤ inc g (y+1) at b
    change inc g y * span x y ≤ inc g (y+1)*span x y at s
    have one : span y (y+1) = 1 := by simp [span]
    change inc g x * span x (y+1) ≤ g (y+1)-g x ∧ g (y+1)-g x ≤ inc g (y+1)*span x (y+1)
    rw [span_add le (Nat.le_succ _),one,Rat.mul_add,Rat.mul_add]
    have id : g (y+1) = g y + inc g y := by unfold inc;grind only
    grind only

theorem slope_between {g : Nat → Rat} (cv : ConvexPrice g) {x y : Nat} (lt : x < y) :
    inc g x ≤ slope g x y ∧ slope g x y ≤ inc g y := by
  obtain ⟨a,b⟩ := bound_steps cv (Nat.le_of_lt lt)
  have e := slope_mul g lt
  rw [← e] at a b
  exact ⟨Rat.le_of_mul_le_mul_right a (span_pos lt),Rat.le_of_mul_le_mul_right b (span_pos lt)⟩

theorem chord {g : Nat → Rat} (cv : ConvexPrice g) {x h y : Nat} (lt : x < y)
    (l : x ≤ h) (u : h ≤ y) : g h-g x ≤ slope g x y * span x h := by
  have a := (bound_steps cv l).2
  have b := (bound_steps cv u).1
  have eq := slope_mul g lt
  rw [span_add l u,Rat.mul_add] at eq
  rcases Rat.le_total (a := inc g h) (b := slope g x y) with low | high
  · exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_right low
      (show 0 ≤ span x h from Rat.natCast_nonneg))
  have c := Rat.mul_le_mul_of_nonneg_right high (show 0 ≤ span h y from Rat.natCast_nonneg)
  grind only

def remainder (g : Nat → Rat) (x : Nat) (r : Rat) (h : Nat) :=
  g (max x h) - g x - r * span x h

theorem finished (g : Nat → Rat) (r : Rat) {x h : Nat} (le : h ≤ x) :
    remainder g x r h = 0 := by
  simp only [remainder,Nat.max_eq_left le,span,Nat.sub_eq_zero_of_le le]
  change g x-g x-r*0 = 0
  grind only

theorem begin_fee {g : Nat → Rat} (cv : ConvexPrice g) (h : Nat) : remainder g 1 0 h = g h := by
  by_cases small : h ≤ 1
  · rw [finished g _ small]
    have : h = 0 ∨ h = 1 := by omega
    rcases this with rfl|rfl
    · exact cv.zero.symm
    · exact cv.base.symm
  rw [remainder,Nat.max_eq_right (by omega),cv.base]
  grind only

theorem pass_knot {g : Nat → Rat} (cv : ConvexPrice g) {x y : Nat}
    (lt : x < y) (r : Rat) (h : Nat) :
    remainder g x r h ≤ (slope g x y-r)*span x h + remainder g y (slope g x y) h := by
  by_cases a : h ≤ x
  · rw [finished g _ a,finished g _ (show h ≤ y by omega),span,Nat.sub_eq_zero_of_le a]
    simp;grind only
  have l : x ≤ h := by omega
  by_cases b : h ≤ y
  · rw [finished g _ b,remainder,Nat.max_eq_right l]
    have := chord cv lt l b
    grind only
  have u : y ≤ h := by omega
  rw [remainder,remainder,Nat.max_eq_right l,Nat.max_eq_right u,span_add (Nat.le_of_lt lt) u]
  have := slope_mul g lt
  grind only

end OddCover.Cuts
