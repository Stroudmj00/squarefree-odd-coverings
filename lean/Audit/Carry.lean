import Audit.SplitTable

/-! Generate the price curves and verify the budget for every possible
pure count, including zero and counts at least the prime. Only the
verified budget is used, so the choice of rounding rule in the
generator has no effect on soundness. -/
namespace OddCover.Ledger

def increasingHull (m : Nat) (goal : Nat → Int) : Ray :=
  let points := (List.range m).scanl (fun old i =>
    let step := max old.2 (goal (i+1) - old.1)
    (old.1+step,step)) ((0,0) : Int × Int)
  ⟨m,(points.map Prod.fst).toArray⟩

def proposed (m p t : Nat) (T : Book) : Move :=
  let splits := T.rays.map (splitRay m p t)
  let charge (x : Nat) :=
    let j := max 1 x
    let bill := sum splits (fun s => s.tax x)
    Intervals.up (bill + ((j-min t j : Nat) : Int)*T.scale) (width p t x)
  let added := charge 1
  ⟨splitRay m p t,increasingHull m (fun x => charge x - added),T.base+added⟩

def checkBudget (s b c : Int) (g : Ray) (splits : List Split) (p t x : Nat) : Bool :=
  let h := factor p t x
  decide (0 ≤ h ∧ h*(width p t x : Int) = common ∧
    common*(s-c-g.eval x) + h*sum splits (fun r => r.tax x) ≤ h*(leftOver p x : Int)*(s-b))

def permit (m p t : Nat) (T : Book) : Bool :=
  let u := proposed m p t T
  let splits := T.rays.map u.resize
  T.rays.all Ray.test && (List.range (m+1)).all (checkBudget T.scale T.base u.base u.one splits p t)

theorem permit_sound {m p t : Nat} {T : Book} (h : permit m p t T = true) :
    (proposed m p t T).ValidFor T m p t := by
  obtain ⟨shapes,caps⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · exact fun f hf => splitRay_ok _ _ _ (List.all_eq_true.mp shapes f hf)
  intro x hx
  have cap := List.all_eq_true.mp caps x (List.mem_range.mpr (Nat.lt_succ_of_le hx))
  unfold checkBudget at cap
  dsimp only at cap
  rw [of_map] at cap
  have result := of_decide_eq_true cap
  exact result

def carry (m p t : Nat) (T : Book) : Book :=
  (proposed m p t T).run T

theorem carry_sound {k m p t : Nat} {T : Book} (hp : IsOddPrime p)
    (h : permit m p t T = true) (law : Law (k*p) (2*m) T) :
    Law k m (carry m p t T) := transfer hp (permit_sound h) law

#print axioms OddCover.Ledger.carry_sound
end OddCover.Ledger
