import Audit.ChordTotals

/-! For one entire hinge, choose a single label maximizing its
contribution across the whole weighted collection of covers. -/
namespace OddCover.Cuts
open OddCover.Ledger OddCover.Fees
set_option maxHeartbeats 900000

def units (O : List Sample) (x d : Nat) :=
  sum O fun o => o.weight * ((Uses d o.rows-x : Nat) : Int)

theorem max_label (O : List Sample) (x H : Nat) :
    ∃ d, ∀ i, i < H → units O x i ≤ units O x d := by
  induction H with
  | zero => exact ⟨0,by intros;omega⟩
  | succ H ih =>
    obtain ⟨d,cap⟩ := ih
    by_cases cmp : units O x H ≤ units O x d
    · exact ⟨d,fun i hi => by
        by_cases e : i = H
        · subst i;exact cmp
        exact cap i (by omega)⟩
    exact ⟨H,fun i hi => by
      by_cases e : i = H
      · subst i;omega
      exact Int.le_trans (cap i (by omega)) (by omega)⟩

variable {k m H : Nat} {O : List Sample}

theorem unit_nonneg (ok : ∀ o ∈ O, Valid k m o) (x d : Nat) : 0 ≤ units O x d := by
  have h := mono (xs := O) (f := fun _ => 0)
    (g := fun o => o.weight*((Uses d o.rows-x : Nat) : Int))
    (fun o ho => Int.mul_nonneg (ok _ ho).pos (by omega))
  rw [const,Int.mul_zero] at h
  exact h

theorem unit_score (ok : ∀ o ∈ O, Valid k m o) (x d : Nat) (c : Int) :
    score O (hingeRay m x c,d) = c*units O x d := by
  unfold score units
  rw [← mul]
  apply Ledger.congr
  intro o ho
  dsimp only [val,hingeRay]
  rw [eval_make _ ((ok _ ho).cap d),Int.mul_left_comm]

def residual (x : Nat) (d : Nat) (r : Rat) (g : Nat → Rat) : List Sample → Rat
  | [] => 0
  | o::os => (o.weight : Rat)*remainder g x r (Uses d o.rows)+residual x d r g os

def bank (O : List Sample) (H x : Nat) (r : Nat → Rat) (g : Nat → Nat → Rat) :=
  sumTo (fun d => residual x d (r d) (g d) O) H

theorem residual_next (ok : ∀ o ∈ O, Valid k m o) {g : Nat → Rat} (cv : ConvexPrice g)
    {x y : Nat} (lt : x < y) (d : Nat) (r : Rat) :
    residual x d r g O ≤ (slope g x y-r)*(units O x d : Rat)+
      residual y d (slope g x y) g O := by
  induction O with
  | nil => simp only [residual,units,nil,Rat.intCast_zero];grind only
  | cons o os ih =>
    have prev := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    have a := Rat.mul_le_mul_of_nonneg_left (pass_knot cv lt r (Uses d o.rows))
      (Rat.intCast_nonneg.mpr (ok _ List.mem_cons_self).pos)
    have units_eq : (units (o::os) x d : Rat) =
        (o.weight : Rat)*span x (Uses d o.rows)+(units os x d : Rat) := by
      simp only [units,cons,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,span]
    rw [residual,residual,units_eq]
    rw [Rat.mul_add] at a
    rw [Rat.mul_add]
    have eq : (o.weight : Rat)*((slope g x y-r)*span x (Uses d o.rows)) =
      (slope g x y-r)*((o.weight : Rat)*span x (Uses d o.rows)) := by grind only
    rw [eq] at a
    grind only

theorem bank_step {g : Nat → Nat → Rat} (ok : ∀ o ∈ O, Valid k m o)
    (cv : ∀ d, ConvexPrice (g d)) {x y : Nat} (lt : x < y)
    (r : Nat → Rat) (under : ∀ d, r d ≤ inc (g d) x)
    (c : Int) (cap : sumTo (fun d => slope (g d) x y-r d) H ≤ (c : Rat)) :
    ∃ z : Pick, z.1 = hingeRay m x c ∧
      bank O H x r g ≤ (score O z : Rat) +
        bank O H y (fun d => slope (g d) x y) g := by
  obtain ⟨best,maximal⟩ := max_label O x H
  refine ⟨(hingeRay m x c,best),rfl,?_⟩
  have localBound (d : Nat) (hd : d < H) :
      residual x d (r d) (g d) O ≤
        (slope (g d) x y-r d)*(units O x best : Rat) +
          residual y d (slope (g d) x y) (g d) O := by
    have p := (Rat.le_iff_sub_nonneg _ _).mp
      (Rat.le_trans (under d) (slope_between (cv d) lt).1)
    have a := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (maximal _ hd)) p
    have b := residual_next ok (cv d) lt d (r d)
    grind only
  have h := sum_mono _ _ _ localBound
  rw [sum_add,total_mul] at h
  have v := Rat.mul_le_mul_of_nonneg_right cap (Rat.intCast_nonneg.mpr (unit_nonneg ok x best))
  rw [unit_score ok,Rat.intCast_mul]
  unfold bank
  grind only

theorem bank_end {g : Nat → Nat → Rat} (ok : ∀ o ∈ O, Valid k m o)
    (r : Nat → Rat) (H : Nat) : bank O H m r g = 0 := by
  have localZero (d : Nat) : residual m d (r d) (g d) O = 0 := by
    induction O with
    | nil => rfl
    | cons o os ih =>
      rw [residual,finished _ _ ((ok _ List.mem_cons_self).cap d),
        ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))]
      grind only
  simp only [bank,localZero,total_zero]

end OddCover.Cuts
