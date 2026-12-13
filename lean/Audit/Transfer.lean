import Audit.Children

/-! Transfer a price certificate by exact comparison on weighted
families. No conditional distributions or limits are required. -/
namespace OddCover.Ledger
set_option maxHeartbeats 850000

structure Move where
  resize : Ray → Split
  one : Ray
  base : Int

def Move.run (u : Move) (T : Book) : Book :=
  ⟨T.scale,u.base,u.one :: T.rays.flatMap (fun f => [(u.resize f).left,(u.resize f).right])⟩

def Move.picks (u : Move) (p : Nat) (Z : List Pick) : List Pick :=
  (u.one,p) :: Z.flatMap (branch p u.resize)

def Budget (u : Move) (T : Book) (p t x : Nat) : Prop :=
  let h := factor p t x
  0 ≤ h ∧ h*(width p t x : Int) = common ∧
  common*(T.scale-u.base-u.one.eval x) +
    h*sum T.rays (fun f => (u.resize f).tax x) ≤
      h*(leftOver p x : Int)*(T.scale-T.base)

def Move.ValidFor (u : Move) (T : Book) (m p t : Nat) : Prop :=
  (∀ f ∈ T.rays, (u.resize f).Admits m p t f) ∧ ∀ x, x ≤ m → Budget u T p t x

theorem move_rays {Z : List Pick} {T : Book} (hz : Z.map Prod.fst = T.rays) (u : Move)
    (p : Nat) : (u.picks p Z).map Prod.fst = (u.run T).rays := by
  simp only [Move.picks,Move.run,List.map_cons,List.map_flatMap,← hz,List.flatMap_map,
    branch,List.map_nil]

theorem unweighted {Z : List Pick} {T : Book} {u : Move} {k p t m : Nat}
    (hp : IsOddPrime p) (hz : Z.map Prod.fst = T.rays)
    (legal : u.ValidFor T m p t) {o : Sample} (v : Valid k m o) :
    let x := Uses p o.rows
    sum (freeList p o.rows) (fun i => sum Z (val (child p t o i))) ≤
      (width p t x : Int)*sum (Z.flatMap (branch p u.resize)) (val o) +
        sum T.rays (fun f => (u.resize f).tax x) := by
  dsimp only
  rw [swap,of_flat,← hz,of_map,← mul,← plus]
  apply mono
  intro z mem
  have a := List.mem_map_of_mem (f := Prod.fst) mem
  rw [hz] at a
  exact child_price hp v u.resize z (legal.1 _ a)

theorem transport {Z : List Pick} {T : Book} {u : Move} {k p t m : Nat}
    (hp : IsOddPrime p) (hz : Z.map Prod.fst = T.rays)
    (legal : u.ValidFor T m p t) {o : Sample} (v : Valid k m o) :
    common*((T.scale-u.base)*o.weight - o.weight*sum (u.picks p Z) (val o)) ≤
    (T.scale-T.base)*weight (offspring p t o) -
      sum (offspring p t o) (fun b => b.weight * sum Z (val b)) := by
  let x := Uses p o.rows
  let h := factor p t x
  let l := (leftOver p x : Int)
  let w := (width p t x : Int)
  let new := sum (Z.flatMap (branch p u.resize)) (val o)
  let tax := sum T.rays (fun f => (u.resize f).tax x)
  let old := sum (freeList p o.rows) (fun i => sum Z (val (child p t o i)))
  obtain ⟨pos,eq,budget⟩ := legal.2 _ (v.cap p)
  change 0 ≤ h at pos
  change h*w = common at eq
  change common*(T.scale-u.base-u.one.eval x) + h*tax ≤ h*l*(T.scale-T.base) at budget
  have a : old ≤ w*new+tax := unweighted hp hz legal v
  have b := Int.mul_le_mul_of_nonneg_left a pos
  rw [Int.mul_add,← Int.mul_assoc,eq] at b
  have c : common*(T.scale-u.base-u.one.eval x) + h*old ≤ h*l*(T.scale-T.base)+common*new :=
    by omega
  have d := Int.mul_le_mul_of_nonneg_left c v.pos
  have total : weight (offspring p t o) = l*(o.weight*h) := by
    unfold weight offspring
    rw [of_map]
    change sum (freeList p o.rows) (fun _ => o.weight*h) = _
    rw [const,(free_spec p o.rows).2.1]
  have scores : sum (offspring p t o) (fun b => b.weight * sum Z (val b)) =
      (o.weight*h)*old := by
    unfold offspring
    rw [of_map]
    exact mul (freeList p o.rows) (o.weight*h) _
  rw [total,scores,Move.picks,cons]
  change common*((T.scale-u.base)*o.weight-o.weight*(u.one.eval x+new)) ≤ _
  grind only

theorem transfer {T : Book} {u : Move} {k p t m : Nat}
    (hp : IsOddPrime p) (legal : u.ValidFor T m p t) (old : Law (k*p) (2*m) T) :
    Law k m (u.run T) := by
  intro O ok
  let kids := O.flatMap (offspring p t)
  have valid : ∀ o ∈ kids, Valid (k*p) (2*m) o := by
    intro o mem
    obtain ⟨r,hr,ho⟩ := List.mem_flatMap.mp mem
    exact valid_child hp (ok _ hr) (legal.2 _ ((ok _ hr).cap p)).1 _ ho
  obtain ⟨Z,hz,ineq⟩ := old kids valid
  refine ⟨u.picks p Z,move_rays hz u p,?_⟩
  rw [by_sample] at ineq ⊢
  let F (o : Sample) := o.weight * sum (u.picks p Z) (val o)
  let G (o : Sample) := o.weight * sum Z (val o)
  have aux (xs : List Sample) (vx : ∀ a ∈ xs, Valid k m a) :
      common*((T.scale-u.base)*weight xs - sum xs F) ≤
        (T.scale-T.base)*weight (xs.flatMap (offspring p t)) - sum (xs.flatMap (offspring p t)) G := by
    induction xs with
    | nil => simp [weight]
    | cons r rs ih =>
      have a := transport hp hz legal (vx _ List.mem_cons_self)
      have b := ih (fun _ m => vx _ (List.mem_cons_of_mem _ m))
      change common*((T.scale-u.base)*r.weight-F r) ≤
        (T.scale-T.base)*weight (offspring p t r)-sum (offspring p t r) G at a
      unfold weight at *
      rw [cons,cons,List.flatMap_cons,append,append]
      simp only [Int.mul_add,Int.mul_sub] at a b ⊢
      omega
  have h := aux O ok
  change (T.scale-T.base)*weight (O.flatMap (offspring p t)) ≤ sum (O.flatMap (offspring p t)) G at ineq
  have step : common*((T.scale-u.base)*weight O-sum O F) ≤ common*0 := by
    rw [Int.mul_zero]
    omega
  have final := Int.le_of_mul_le_mul_left step (show 0 < common by decide)
  exact Int.le_of_sub_nonpos final

#print axioms OddCover.Ledger.transfer
end OddCover.Ledger
