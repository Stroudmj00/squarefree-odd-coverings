import Audit.Support
import Audit.LowGrid

/-! The general low-prime box for the uniform estimate. None of
the bounds depend on the size of the exceptional prime. -/
namespace OddCover.Wide
open OddCover.Low OddCover.Grid

theorem bezout (n m : Nat) :
    ∃ a b : Int, (n : Int)*a + (m : Int)*b = (n.gcd m : Int) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases z : n = 0
    · subst n
      exact ⟨0,1,by simp⟩
    obtain ⟨a,b,h⟩ := ih (m % n) (Nat.mod_lt _ (by omega)) n
    rw [Int.natCast_emod,Int.emod_def] at h
    refine ⟨b-((m : Int)/n)*a,a,?_⟩
    rw [Nat.gcd_rec,← h]
    grind only

theorem cop15 {p : Nat} (hp : IsOddPrime p) (big : 7 ≤ p) : p.Coprime 15 := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2.2 _ (Nat.gcd_dvd_left p 15) with h|h
  · exact h
  have d := Nat.gcd_dvd_right p 15
  rw [h] at d
  have tab : ((List.range 16).all fun n => decide (n ∣ 15 → 7 ≤ n → n = 15)) = true :=
    by decide +kernel
  have := Nat.le_of_dvd (by decide : 0 < 15) d
  have e := (of_decide_eq_true (List.all_eq_true.mp tab p (List.mem_range.mpr (by omega)))) d big
  subst p
  have := hp.2.2 3 (by decide)
  omega

theorem factor_cases {p m : Nat} (hp : IsOddPrime p) (big : 7 ≤ p) (dv : m ∣ 15*p) :
    m = 1 ∨ m = 3 ∨ m = 5 ∨ m = p ∨ m = 15 ∨ m = 3*p ∨ m = 5*p ∨ m = 15*p := by
  have small (r : Nat) (hd : r ∣ 15) : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 15 := by
    have tab : ((List.range 16).all fun n =>
      decide (n ∣ 15 → n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15)) = true := by decide +kernel
    have := Nat.le_of_dvd (by decide : 0 < 15) hd
    exact of_decide_eq_true (List.all_eq_true.mp tab r (List.mem_range.mpr (by omega))) hd
  rcases hp.2.2 _ (Nat.gcd_dvd_left p m) with h|h
  · have cop := (Nat.coprime_iff_gcd_eq_one.mpr h).symm
    have := small m (cop.dvd_of_dvd_mul_right dv)
    omega
  · have pd := Nat.gcd_dvd_right p m
    rw [h] at pd
    have eq := Nat.div_mul_cancel pd
    have sm : m/p ∣ 15 :=
      Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < p) (by rw [eq]; exact dv)
    rcases small _ sm with h'|h'|h'|h' <;> rw [h'] at eq <;> omega

def Width (w : Nat) := w = 3 ∨ w = 4 ∨ w = 5

def box (w : Nat) : List Cell :=
  (List.range 2).flatMap fun i => (List.range 4).flatMap fun j =>
    (List.range w).map fun k => ⟨i,j,k⟩

theorem mem_box {w : Nat} {x : Cell} : x ∈ box w ↔ x.i < 2 ∧ x.j < 4 ∧ x.k < w := by
  cases x
  simp [box]
  grind

def strip (a b c : Nat) (x : Cell) : Bool :=
  !((x.i == 0 && x.j == 0) || (x.i == a && x.k == 0) ||
    (x.j == b && x.k == c))

def openCells (w a b c : Nat) := (box w).filter (strip a b c)
def live (w a b c : Nat) (u : Cell) := (openCells w a b c).erase u

structure Axes (C : List Row) (p w : Nat) where
  i : Nat → Nat
  j : Nat → Nat
  k : Nat → Nat
  left : Picks C 3 2 i
  middle : Picks C 5 4 j
  right : Picks C p w k
  u : Int
  v : Int
  eq : 15*u + (p : Int)*v = 1

variable {C : List Row} {p w : Nat}

def phase (F : Axes C p w) (x : Cell) : Int :=
  let lo := 10*(F.i x.i : Int)+6*(F.j x.j : Int)
  lo + 15 * (F.u * ((F.k x.k : Int)-lo))

theorem digits (F : Axes C p w) {x : Cell} (hx : x ∈ box w) (t : Int) :
    (phase F x + ((15*p : Nat) : Int)*t) % 3 = (F.i x.i : Int) ∧
    (phase F x + ((15*p : Nat) : Int)*t) % 5 = (F.j x.j : Int) ∧
    (phase F x + ((15*p : Nat) : Int)*t) % (p : Int) = (F.k x.k : Int) := by
  obtain ⟨hi,hj,hk⟩ := mem_box.mp hx
  have := F.left.lt _ hi
  have := F.middle.lt _ hj
  have := F.right.lt _ hk
  rw [Int.natCast_mul,show ((15 : Nat) : Int) = 15 by rfl,Int.mul_assoc]
  constructor
  · dsimp only [phase]; omega
  constructor
  · dsimp only [phase]; omega
  have key : phase F x + 15*((p : Int)*t) =
      (F.k x.k : Int) + (p : Int) * (15*t - F.v*((F.k x.k : Int)-
        (10*(F.i x.i : Int)+6*(F.j x.j : Int)))) := by
    have eq := F.eq
    unfold phase
    grind only
  rw [key,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]

end OddCover.Wide
