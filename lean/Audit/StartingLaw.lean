import Audit.Batch

/-! Start the finite price law from the actual suffix cost. The bound
on row moduli is chosen after the collection of covers is given. -/
namespace OddCover.Cuts
open OddCover.Ledger OddCover.Fees
open OddCover.Recursion (ceiling ceiling_bound)
set_option maxHeartbeats 900000

variable {k m H B : Nat} {O : List Sample} {V : Nat → Rat} {f : Nat → Nat → Rat}

theorem bank_start (fee : Prices V k B H f) (ok : ∀ o ∈ O, Valid k m o)
    (cap : ∀ o ∈ O, ∀ r ∈ o.rows, r.modulus ≤ B)
    (b : Int) (vb : (scale : Rat)*V 1 ≤ (b : Rat)) :
    ((scale-b : Int) : Rat)*(weight O : Rat) ≤
      bank O H 1 (fun _ => 0) (scaledPrice f) := by
  induction O with
  | nil => simp only [weight,nil,Rat.intCast_zero,bank,residual,total_zero];grind only
  | cons o os ih =>
    have prev := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
      (fun _ h => cap _ (List.mem_cons_of_mem _ h))
    have v := ok o List.mem_cons_self
    have cover := fee.cover o.rows v.tail (cap o List.mem_cons_self) v.cov
    have cost := Rat.mul_le_mul_of_nonneg_left cover scale_nonneg
    have q : ((scale-b : Int) : Rat) ≤ (scale : Rat)*sumTo (fun d => f d (Uses d o.rows)) H := by
      rw [Rat.intCast_sub]
      grind only
    have paid := Rat.mul_le_mul_of_nonneg_left q (Rat.intCast_nonneg.mpr v.pos)
    have first (d : Nat) : remainder (scaledPrice f d) 1 0 (Uses d o.rows) =
        (scale : Rat)*f d (Uses d o.rows) := begin_fee (scaled_convex (fee.convex d)) _
    have split : bank (o::os) H 1 (fun _ => 0) (scaledPrice f) =
        (o.weight : Rat)*((scale : Rat)*sumTo (fun d => f d (Uses d o.rows)) H) +
          bank os H 1 (fun _ => 0) (scaledPrice f) := by
      simp only [bank,residual,first,sum_add,total_smul]
    rw [split,show weight (o::os) = o.weight + weight os by rfl,Rat.intCast_add]
    grind only

theorem interpolate (fee : Prices V k B H f) (ok : ∀ o ∈ O, Valid k m o)
    (a : Node) (ns : List Node) (ord : wellSpaced m a ns = true) (pos : 1 ≤ a.x)
    (data : ∀ b ∈ a::ns, b.Valid V)
    (prev : Int) (r : Nat → Rat)
    (under : ∀ d, r d ≤ inc (scaledPrice f d) a.x)
    (low : (prev : Rat) ≤ sumTo r H) :
    ∃ Z : List Pick, Z.map Prod.fst = pieces m prev a ns ∧
       bank O H a.x r (scaledPrice f) ≤ (sum Z (score O) : Rat) := by
  have cv (d : Nat) := scaled_convex (fee.convex d)
  induction ns generalizing a prev r with
  | nil =>
    have eq : a.x = m := eq_of_beq ord
    refine ⟨[],rfl,?_⟩
    rw [eq,bank_end ok,nil,Rat.intCast_zero]
    exact Rat.le_refl
  | cons b bs ih =>
    obtain ⟨lt0,next⟩ := Bool.and_eq_true_iff.mp ord
    have lt : a.x < b.x := of_decide_eq_true lt0
    have more := fun c hc => data c (List.mem_cons_of_mem _ hc)
    obtain ⟨l,u⟩ := rounded_slopes fee (data _ List.mem_cons_self) (more _ List.mem_cons_self) pos lt
    have cap : sumTo (fun d => slope (scaledPrice f d) a.x b.x-r d) H ≤
        ((slopeHi a b - prev : Int) : Rat) := by
      rw [total_sub,Rat.intCast_sub]
      grind only
    obtain ⟨z,hz,step⟩ := bank_step ok cv lt r under _ cap
    obtain ⟨Z,shape,h⟩ := ih b next (by omega) more (slopeLo a b)
      (fun d => slope (scaledPrice f d) a.x b.x) (fun d => (slope_between (cv d) lt).2) l
    refine ⟨z::Z,by rw [List.map_cons,hz,shape,pieces],?_⟩
    rw [cons,Rat.intCast_add]
    grind only

theorem start_sound {ns : List Node} (order : ordered m ns = true) (data : Data k ns) :
    Law k m (startBook m ns) := by
  cases ns with
  | nil => contradiction
  | cons a ns =>
    intro O ok
    obtain ⟨eq,ord⟩ := Bool.and_eq_true_iff.mp order
    have atOne : a.x = 1 := eq_of_beq eq
    obtain ⟨ps,s,v⟩ := data
    let B := ceiling (O.map Sample.rows)
    obtain ⟨H,_,f,fee⟩ := independent s B
    have cap : ∀ o ∈ O, ∀ r ∈ o.rows, r.modulus ≤ B :=
      fun _ h => ceiling_bound (List.mem_map_of_mem (f := Sample.rows) h)
    have init := (v a List.mem_cons_self).2
    rw [atOne] at init
    have lower := bank_start fee ok cap a.hi init
    have under (d : Nat) : 0 ≤ inc (scaledPrice f d) a.x :=
      (Rat.le_iff_sub_nonneg _ _).mp
        ((scaled_convex (fee.convex d)).mono _ _ (Nat.le_succ _))
    obtain ⟨Z,shape,upper⟩ := interpolate fee ok a ns ord (by omega) v 0 (fun _ => 0)
      under (by rw [total_zero,Rat.intCast_zero];exact Rat.le_refl)
    rw [atOne] at upper
    refine ⟨Z,shape,?_⟩
    change (scale-a.hi)*weight O ≤ _
    exact Rat.intCast_le_intCast.mp (by rw [Rat.intCast_mul];exact Rat.le_trans lower upper)

#print axioms OddCover.Cuts.start_sound
end OddCover.Cuts
