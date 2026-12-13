import Audit.Independent
import Audit.TableCheck

/-! Kernel checks of the seven final Part I signs at the displayed
outward-rounded endpoints. Deriving those endpoints from the long prime
schedules and deriving the hinge estimates from the grids are separate. -/
namespace OddCover.Signs
open OddCover.Recursion OddCover.Compare OddCover.Stride
set_option maxRecDepth 2500
set_option maxHeartbeats 600000

inductive Case where
  | five | three | threeD | four | fourD | wide | wideD
  deriving DecidableEq, Repr

def terms (a b c d e : Nat) :=
  List.replicate a 1 ++ List.replicate b 2 ++ List.replicate c 3 ++
  List.replicate d 4 ++ List.replicate e 8

def benchmarkList : Case → List Nat
  | .five => terms 0 2 0 1 0
  | .three => terms 0 8 0 6 1
  | .threeD => terms 1 6 1 5 1
  | .four => terms 2 12 0 7 1
  | .fourD => terms 4 9 1 6 1
  | .wide => terms 4 16 0 8 1
  | .wideD => terms 6 13 1 7 1

def profile : Case → List Nat
  | .five => [3,5,2,1,0,0,0,0,0]
  | .three => [15,33,18,11,4,3,2,1,0]
  | .threeD => [14,30,17,10,4,3,2,1,0]
  | .four => [22,40,20,12,4,3,2,1,0]
  | .fourD => [21,36,19,11,4,3,2,1,0]
  | .wide => [29,47,22,13,4,3,2,1,0]
  | .wideD => [28,43,21,12,4,3,2,1,0]

def bound (a b c d : Nat) : Nat → Nat
  | 1 => 2*a
  | 2 => 2*b
  | 3 => b+c
  | 4 => 2*c
  | 8 => 2*d
  | _ => 0

def endpoint2 : Case → Nat → Nat
  | .five | .wide | .wideD => bound 11049839 187096826 2021325676 9417773534
  | .three | .threeD => bound 3586610 72686045 1246135927 6548959550
  | .four | .fourD => bound 6379190 128682313 1684308314 8296360780

def unit : Nat := 2000000000

theorem list_check (c : Case) :
    (benchmarkList c).length :: ((List.range 8).map
      (fun i => excess (benchmarkList c) (i+1))) = profile c ∧
    ((benchmarkList c).all fun n => decide (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8)) = true ∧
    endpoint2 c 1 < unit ∧ 2*endpoint2 c 3 = endpoint2 c 2 + endpoint2 c 4 ∧
    ((benchmarkList c).map (endpoint2 c)).sum < unit * (benchmarkList c).length := by
  cases c <;> decide +kernel

def paddedList (c : Case) (extra : Nat) := List.replicate extra 1 ++ benchmarkList c

theorem strict (c : Case) (extra : Nat) :
    ((paddedList c extra).map (endpoint2 c)).sum < unit * (paddedList c extra).length := by
  induction extra with
  | zero => exact (list_check c).2.2.2.2
  | succ n ih =>
    rw [show paddedList c (n+1) = 1 :: paddedList c n by simp [paddedList,List.replicate_succ],
      List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have := (list_check c).2.2.1
    omega

def Fits (c : Case) (V : Nat → Rat) : Prop :=
  ∀ n, n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 → (unit : Rat)*V n ≤ endpoint2 c n

variable {k j : Nat} {ps : List Nat} {t : Nat → Nat}

theorem fits_all (s : Schedule k j ps t) {c : Case} (fits : Fits c (diagonal j t ps))
    (extra : Nat) (n : Nat) (mem : n ∈ paddedList c extra) :
    (unit : Rat)*diagonal j t ps n ≤ endpoint2 c n := by
  rcases List.mem_append.mp mem with h|h
  · have one : n = 1 := (List.eq_of_mem_replicate h)
    exact fits _ (Or.inl one)
  have opts : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 :=
    of_decide_eq_true (List.all_eq_true.mp (list_check c).2.1 n h)
  by_cases three : n = 3
  · subst n
    have mid := Fees.diagonal_midpoint s 2 (by decide)
    have mul := Rat.mul_le_mul_of_nonneg_left mid
      (show 0 ≤ (unit : Rat) from Rat.natCast_nonneg)
    have a := fits 2 (by decide)
    have b := fits 4 (by decide)
    have eq := congrArg (fun i : Nat => (i : Rat)) (list_check c).2.2.2.1
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at eq
    change (unit : Rat)*(2*diagonal j t ps 3) ≤
      (unit : Rat)*(diagonal j t ps 2 + diagonal j t ps 4) at mul
    rw [show (unit : Rat)*(2*diagonal j t ps 3) = 2*((unit : Rat)*diagonal j t ps 3)
      by grind only,show (unit : Rat)*(diagonal j t ps 2+diagonal j t ps 4) =
        unit*diagonal j t ps 2+unit*diagonal j t ps 4 by grind only] at mul
    grind only
  exact fits _ (by omega)

theorem sum_le (L : List Nat) (V : Nat → Rat) (c : Case)
    (upper : ∀ n ∈ L, (unit : Rat)*V n ≤ endpoint2 c n) :
    (unit : Rat)*(L.map V).sum ≤ ((L.map (endpoint2 c)).sum : Rat) := by
  induction L with
  | nil => change (unit : Rat)*0 ≤ 0; grind only
  | cons n L ih =>
    have a := upper n List.mem_cons_self
    have b := ih (fun _ h => upper _ (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Rat.natCast_add]
    rw [show (unit : Rat)*(V n+(L.map V).sum) = unit*V n+unit*(L.map V).sum by grind only]
    grind only

/-- The displayed endpoints suffice for all seven strict contradictions,
including arbitrary extra cells in a padded list. -/
theorem exclude (s : Schedule k j ps t) (c : Case) (fits : Fits c (diagonal j t ps))
    (extra : Nat) (Rs : List (List Row)) (valid : ∀ R ∈ Rs, TailRows k R ∧ Covers R)
    (len : Rs.length = (paddedList c extra).length)
    (major : ∀ d a, hinge (Rs.map counts) d a ≤ excess (paddedList c extra) a) : False := by
  have lower := comparison s Rs valid _ len major
  rw [len] at lower
  have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left lower
    (show 0 ≤ (unit : Rat) from Rat.natCast_nonneg))
    (sum_le _ _ c (fits_all s fits extra))
  have lt := Rat.natCast_lt_natCast.mpr (strict c extra)
  rw [Rat.natCast_mul] at lt
  exact (Rat.not_lt.mpr h) lt

#print axioms OddCover.Signs.list_check
#print axioms OddCover.Signs.exclude
end OddCover.Signs
