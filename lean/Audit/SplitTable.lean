import Audit.Transfer
import Audit.Intervals

/-! Linear-time tables of the odd and even parts and of the upper
costs used by the transfer. -/
namespace OddCover.Ledger
set_option maxHeartbeats 750000

def acc (delta : Nat → Int) : Nat → Array Int
  | 0 => #[0]
  | n+1 =>
    let a := acc delta n
    a.push (a.getD n 0 + delta n)

theorem acc_size (delta : Nat → Int) (n : Nat) : (acc delta n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [acc,Array.size_push,ih]

theorem acc_spec (delta : Nat → Int) (m n i : Nat) (le : i ≤ n) :
    (acc delta n).getD i 0 = steps m delta i := by
  induction n generalizing i with
  | zero => have : i = 0 := by omega
            subst i;rfl
  | succ n ih =>
    rw [acc,Array.getD_eq_getD_getElem?,Array.getElem?_push,acc_size]
    split
    · next eq => subst i;rw [ih n (Nat.le_refl _),steps];rfl
    · next eq => rw [← Array.getD_eq_getD_getElem?];exact ih i (by omega)

def cumulative (m : Nat) (delta : Nat → Int) : Ray := ⟨m,acc delta m⟩

def tolls (m : Nat) (f l r : Ray) : Int → Int :=
  let odd := acc (fun i => f.eval (2*i+2)-f.eval (2*i+1)) m
  let even := acc (fun i => f.eval (2*i+1)-f.eval (2*i)) m
  fun w => peak ((List.range (m+1)).map fun a =>
    (w-1)*f.eval a + odd.getD a 0 - w*l.eval a) +
    peak ((List.range (m+1)).map fun b => even.getD b 0 - w*r.eval b)

theorem tolls_eq (m : Nat) (f l r : Ray) (w : Int) :
    tolls m f l r w = tollAt m f l r w := by
  unfold tolls tollAt
  congr 2 <;> apply List.map_congr_left <;> intro i mem <;>
    have h : i ≤ m := Nat.le_of_lt_succ (List.mem_range.mp mem)
  · rw [acc_spec _ f.m m i h];rfl
  · rw [acc_spec _ f.m m i h];rfl

def splitCache (m p t : Nat) (f l r : Ray) : Split :=
  let pay := tolls m f l r
  let a := make t (fun j => pay (p-j : Nat))
  ⟨l,r,fun x => a.eval (min t (max 1 x))⟩

theorem splitCache_ok (m p t : Nat) {f : Ray} (test : f.test = true) (l r : Ray) :
    (splitCache m p t f l r).Admits m p t f := by
  have hf := Ray.good test
  have z : f.eval 0 = 0 := by
    have b := of_decide_eq_true (Bool.and_eq_true_iff.mp test).1
    simp [Ray.eval,b.2.1]
  refine ⟨hf,?_⟩
  intro x a b _ ha hb
  dsimp only [splitCache]
  rw [eval_make _ (Nat.min_le_left t _),tolls_eq]
  exact toll_spec hf z l r _ ha hb

def splitRay (m p t : Nat) (f : Ray) : Split :=
  let l := cumulative m (fun i => if i = 0 then 0 else
    let w : Int := width p t i
    Intervals.up ((w-1)*(f.eval (i+1)-f.eval i) + (f.eval (2*i+2)-f.eval (2*i+1))) w)
  let r := cumulative m (fun i => if i = 0 then 0 else
    Intervals.up (f.eval (2*i+1)-f.eval (2*i)) (width p t i))
  splitCache m p t f l r

theorem splitRay_ok (m p t : Nat) {f : Ray} (test : f.test = true) :
    (splitRay m p t f).Admits m p t f := splitCache_ok _ _ _ test _ _

end OddCover.Ledger
