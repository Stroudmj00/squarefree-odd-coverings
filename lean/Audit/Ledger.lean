import Audit.Independent
import Audit.Reduction

/-! Finite weighted collections of actual coverings. The same label
must price a whole ray in the entire collection. This is the dual
form of the fixed shares in Part II. -/
namespace OddCover.Ledger
open OddCover.Stride OddCover.Rect

variable {α β : Type}

def sum (xs : List α) (f : α → Int) : Int := (xs.map f).sum

@[simp] theorem nil (f : α → Int) : sum [] f = 0 := rfl
@[simp] theorem cons (x : α) (xs : List α) (f : α → Int) :
    sum (x::xs) f = f x + sum xs f := rfl

theorem append (xs ys : List α) (f : α → Int) :
    sum (xs++ys) f = sum xs f + sum ys f := by
  simp [sum]

theorem of_map (xs : List α) (f : α → β) (g : β → Int) :
    sum (xs.map f) g = sum xs (fun x => g (f x)) := by
  simp [sum,Function.comp_def]

theorem of_flat (xs : List α) (f : α → List β) (g : β → Int) :
    sum (xs.flatMap f) g = sum xs (fun x => sum (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,append,ih,cons]

theorem congr {xs : List α} {f g : α → Int} (h : ∀ x ∈ xs, f x = g x) :
    sum xs f = sum xs g := congrArg List.sum (List.map_congr_left h)

theorem mono {xs : List α} {f g : α → Int} (h : ∀ x ∈ xs, f x ≤ g x) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h _ List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem const (xs : List α) (v : Int) : sum xs (fun _ => v) = xs.length * v := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [cons,ih,List.length_cons,Int.natCast_succ,Int.add_mul];omega

theorem plus (xs : List α) (f g : α → Int) :
    sum xs (fun x => f x + g x) = sum xs f + sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons,ih,cons,cons];omega

theorem mul (xs : List α) (a : Int) (f : α → Int) :
    sum xs (fun x => a*f x) = a*sum xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [cons,ih,cons,Int.mul_add]

theorem swap (xs : List α) (ys : List β) (f : α → β → Int) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [const]
  | cons x xs ih => simp only [cons,ih,plus]

structure Ray where
  m : Nat
  values : Array Int
  deriving Repr

def Ray.atN (f : Ray) (i : Nat) : Int := f.values.getD i 0

def Ray.eval (f : Ray) (i : Nat) : Int :=
  if i ≤ f.m then f.atN i else
  f.atN f.m + ((i-f.m : Nat) : Int)*(f.atN f.m-f.atN (f.m-1))

def make (m : Nat) (f : Nat → Int) : Ray :=
  ⟨m,((List.range (m+1)).map f).toArray⟩

theorem eval_make {m i : Nat} (f : Nat → Int) (hi : i ≤ m) :
    (make m f).eval i = f i := by
  have h : i < m+1 := by omega
  simp [Ray.eval,Ray.atN,make,Array.getD,hi,h]

def Ray.test (f : Ray) : Bool :=
  decide (1 ≤ f.m ∧ f.atN 0 = 0 ∧ f.atN 1 = 0) &&
    (List.range (f.m-1)).all fun i => decide
      (f.atN (i+1) - f.atN i ≤ f.atN (i+2) - f.atN (i+1))

structure Good (f : Ray) : Prop where
  convex : Convex f.eval
  mono : ∀ i j, i ≤ j → f.eval i ≤ f.eval j
  pos : ∀ i, 0 ≤ f.eval i

structure Book where
  scale : Int
  base : Int
  rays : List Ray
  deriving Repr

structure Sample where
  rows : List Row
  weight : Int

structure Valid (k m : Nat) (o : Sample) : Prop where
  pos : 0 ≤ o.weight
  tail : TailRows k o.rows
  cov : Covers o.rows
  cap : ∀ d : Nat, Uses d o.rows ≤ m

abbrev Pick := Ray × Nat

def val (o : Sample) (z : Pick) : Int :=
  z.1.eval (Uses z.2 o.rows)

def score (O : List Sample) (z : Pick) : Int :=
  sum O fun o => o.weight * val o z

def weight (O : List Sample) : Int := sum O Sample.weight

/-- One choice of a physical label for each entire price curve, selected
after the whole weighted collection of coverings has been specified. -/
def Law (k m : Nat) (T : Book) : Prop :=
  ∀ O : List Sample, (∀ o ∈ O, Valid k m o) →
    ∃ Z : List Pick, Z.map Prod.fst = T.rays ∧ (T.scale-T.base)*weight O ≤ sum Z (score O)


theorem chain (g : Nat → Int) (h : ∀ n, g n ≤ g (n+1)) :
    ∀ i j, i ≤ j → g i ≤ g j := by
  intro i j le
  induction le with
  | refl => exact Int.le_refl _
  | @step k _ ih => exact Int.le_trans ih (h k)

theorem Ray.good {f : Ray} (checked : f.test = true) : Good f := by
  obtain ⟨ok,adj⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨pos,z,o⟩ := of_decide_eq_true ok
  have endval (i : Nat) (hi : f.m ≤ i) :
      f.eval i = f.atN f.m + ((i-f.m : Nat) : Int)*(f.atN f.m-f.atN (f.m-1)) := by
    unfold Ray.eval
    split
    · next h =>
      have : i = f.m := by omega
      simp [this]
    · rfl
  have final (i : Nat) (hi : f.m ≤ i+1) :
      f.eval (i+1) - f.eval i = f.atN f.m-f.atN (f.m-1) := by
    by_cases m : f.m ≤ i
    · rw [endval _ hi,endval _ m,show i+1-f.m = i-f.m+1 by omega,Int.natCast_succ,Int.add_mul]
      omega
    · have e : i+1 = f.m := by omega
      simp only [Ray.eval,if_pos (show i+1 ≤ f.m by omega),if_pos (show i ≤ f.m by omega)]
      rw [e,show i = f.m-1 by omega]
  have step (i : Nat) :
      f.eval (i+1)-f.eval i ≤ f.eval (i+2)-f.eval (i+1) := by
    by_cases m : f.m ≤ i+1
    · rw [final _ m,final (i+1) (by omega)]
      exact Int.le_refl _
    · have l := of_decide_eq_true (List.all_eq_true.mp adj i (List.mem_range.mpr (by omega)))
      simp only [Ray.eval,if_pos (show i ≤ f.m by omega),if_pos (show i+1 ≤ f.m by omega),
        if_pos (show i+2 ≤ f.m by omega)]
      exact l
  have cv : Convex f.eval := chain (fun n => f.eval (n+1)-f.eval n) step
  have zero : f.eval 0 = 0 := by simp [Ray.eval,z]
  have one : f.eval 1 = 0 := by simp [Ray.eval,pos,o]
  have mo := chain f.eval (by
    intro i
    have l := cv 0 i (Nat.zero_le _)
    change f.eval 1 - f.eval 0 ≤ _ at l
    omega)
  exact ⟨cv,mo,fun i => by rw [← zero];exact mo 0 i (Nat.zero_le _)⟩

theorem by_sample (O : List Sample) (Z : List Pick) :
    sum Z (score O) = sum O (fun o => o.weight * sum Z (val o)) := by
  unfold score
  rw [swap]
  apply congr
  intro o _
  exact mul Z o.weight (val o)

end OddCover.Ledger
