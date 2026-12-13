import Audit.Ledger

/-! A finite certificate for transferring one price across one prime.
The odd and even increments split the mixed term f(A+B). This avoids
a quadratic grid of checks in the two counts. -/
namespace OddCover.Ledger
set_option maxHeartbeats 650000

def steps (n : Nat) (delta : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => steps n delta i + delta i

def oddPart (f : Ray) := steps f.m fun i => f.eval (2*i+2) - f.eval (2*i+1)
def evenPart (f : Ray) := steps f.m fun i => f.eval (2*i+1) - f.eval (2*i)

theorem diagonal (f : Ray) (n : Nat) :
    f.eval (2*n) = f.eval 0 + oddPart f n + evenPart f n := by
  induction n with
  | zero => simp [oddPart,evenPart,steps]
  | succ i ih =>
    unfold oddPart evenPart at *
    simp only [Nat.mul_succ,steps]
    omega

theorem interlace {f : Ray} (good : Good f) (z : f.eval 0 = 0) (a b : Nat) :
    f.eval (a+b) ≤ oddPart f a + evenPart f b := by
  have center (i : Nat) : f.eval (i+i) = oddPart f i + evenPart f i := by
    have h := diagonal f i
    rw [z,Int.zero_add,show 2*i=i+i by omega] at h
    exact h
  rcases Nat.le_total a b with ab|ba
  · induction ab with
    | refl => exact Int.le_of_eq (center _)
    | @step i le ih =>
      change a ≤ i at le
      have h := good.convex (a+i) (2*i) (by omega)
      change f.eval (a+i+1) ≤ _
      have e : evenPart f (i+1) = evenPart f i + (f.eval (2*i+1)-f.eval (2*i)) := by
        unfold evenPart;rw [steps]
      rw [e];omega
  · induction ba with
    | refl => exact Int.le_of_eq (center _)
    | @step i le ih =>
      change b ≤ i at le
      have h := good.convex (i+b) (2*i+1) (by omega)
      have e : oddPart f (i+1) = oddPart f i + (f.eval (2*i+2)-f.eval (2*i+1)) := by
        unfold oddPart;rw [steps]
      rw [show i.succ+b = i+b+1 by omega,e]
      change f.eval (i+b+1)-_ ≤ f.eval (2*i+2)-_ at h
      omega

def peak : List Int → Int
  | [] => 0
  | x::xs => max x (peak xs)

theorem peak_upper {x : Int} {xs : List Int} (h : x ∈ xs) : x ≤ peak xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · rw [peak];exact Int.le_max_left _ _
    · rw [peak];exact Int.le_trans (ih mem) (Int.le_max_right _ _)

def width (p t x : Nat) := p - min t (max 1 x)
def leftOver (p x : Nat) := p - max 1 x

def tollAt (m : Nat) (f l r : Ray) (w : Int) :=
  peak ((List.range (m+1)).map fun a =>
    (w-1)*f.eval a + oddPart f a - w*l.eval a) +
  peak ((List.range (m+1)).map fun b => evenPart f b - w*r.eval b)

theorem toll_spec {m : Nat} {f : Ray} (good : Good f) (zero : f.eval 0 = 0)
    (l r : Ray) (w : Int) {a b : Nat} (ha : a ≤ m) (hb : b ≤ m) :
    (w-1)*f.eval a + f.eval (a+b) ≤
      w*(l.eval a + r.eval b) + tollAt m f l r w := by
  have u := peak_upper (List.mem_map_of_mem (f := fun a =>
    (w-1)*f.eval a + oddPart f a - w*l.eval a) (List.mem_range.mpr (Nat.lt_succ_of_le ha)))
  have v := peak_upper (List.mem_map_of_mem (f := fun b =>
    evenPart f b - w*r.eval b) (List.mem_range.mpr (Nat.lt_succ_of_le hb)))
  simp only [Nat.succ_eq_add_one] at u v
  have h := interlace good zero a b
  unfold tollAt
  rw [Int.mul_add]
  omega

end OddCover.Ledger
