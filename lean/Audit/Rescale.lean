import Audit.Knots

/-! Rescale at the end of the computation. Pointwise domination is
checked directly, with a separate test for convexity and for the base. -/
namespace OddCover.Ledger
open OddCover.Intervals
set_option maxHeartbeats 600000

def reduceRay (m : Nat) (d : Int) (f : Ray) : Ray :=
  cumulative m (fun i => up (f.eval (i+1)-f.eval i) d)

def compress (m : Nat) (d : Int) (T : Book) : Book :=
  ⟨T.scale / d,up T.base d,T.rays.map (reduceRay m d)⟩

def checkReduce (m : Nat) (d : Int) (T : Book) : Bool :=
  decide (0 < d ∧ (T.scale/d)*d = T.scale ∧ T.base ≤ d*up T.base d) &&
  T.rays.all fun f =>
    let g := reduceRay m d f
    (List.range (m+1)).all fun i => decide (f.eval i ≤ d*g.eval i)

theorem compress_sound {k m : Nat} {d : Int} {T : Book} (ok : checkReduce m d T = true)
    (law : Law k m T) : Law k m (compress m d T) := by
  obtain ⟨basic,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pos,exactScale,ub⟩ := of_decide_eq_true basic
  intro O valid
  obtain ⟨Z,shape,h⟩ := law O valid
  let mapPick (z : Pick) : Pick := (reduceRay m d z.1,z.2)
  refine ⟨Z.map mapPick,?_,?_⟩
  · simp only [compress,← shape,List.map_map,Function.comp_def,mapPick]
  have upper : sum Z (score O) ≤ d * sum (Z.map mapPick) (score O) := by
    rw [of_map,← mul]
    apply mono
    intro z hz
    have mem := List.mem_map_of_mem (f := Prod.fst) hz
    rw [shape] at mem
    have each := List.all_eq_true.mp all _ mem
    unfold score
    rw [← mul]
    apply mono
    intro o ho
    have u := of_decide_eq_true (List.all_eq_true.mp each (Uses z.2 o.rows)
      (List.mem_range.mpr (Nat.lt_succ_of_le ((valid o ho).cap _))))
    have v := Int.mul_le_mul_of_nonneg_left u (valid _ ho).pos
    rw [Int.mul_left_comm] at v
    exact v
  have nonneg : 0 ≤ weight O := by
    have a := mono (xs := O) (f := fun _ => 0) (g := Sample.weight)
      (fun _ h => (valid _ h).pos)
    rw [const,Int.mul_zero] at a
    exact a
  have cmp : d*((compress m d T).scale-(compress m d T).base) ≤ T.scale-T.base := by
    dsimp only [compress]
    rw [Int.mul_sub,Int.mul_comm d (T.scale/d),exactScale]
    omega
  apply Int.le_of_mul_le_mul_left _ pos
  rw [← Int.mul_assoc]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right cmp nonneg) (Int.le_trans h upper)

end OddCover.Ledger
