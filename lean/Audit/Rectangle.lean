import Std

/-!
Integer version of the rectangular bound in II.5. The prices in a final
table are scaled by 10^9. These lemmas apply to any integer-valued price
with nondecreasing differences, including at arguments larger than 32
if the price is extended by its final slope.
-/
namespace OddCover.Rect

def Mass {α : Type} (xs : List α) (g : α → Nat) : Nat :=
  (xs.map g).sum

def Cost {α : Type} (xs : List α) (g : α → Int) : Int :=
  (xs.map g).sum

def Convex (f : Nat → Int) : Prop :=
  ∀ i j : Nat, i ≤ j → f (i+1) - f i ≤ f (j+1) - f j

variable {α β : Type} {f : Nat → Int}

theorem superadd (hf : Convex f) (a x y : Nat) :
    f (a+x) + f (a+y) ≤ f a + f (a+x+y) := by
  induction y with
  | zero => simp [Int.add_comm]
  | succ y ih =>
    have h := hf (a+y) (a+x+y) (by omega)
    simp only [Nat.add_succ, Nat.add_zero] at *
    omega

theorem midpoint (hf : Convex f) (x y : Nat) :
    2 * f (x+y) ≤ f (2*x) + f (2*y) := by
  rcases Nat.le_total x y with h|h
  · have h' := superadd hf (2*x) (y-x) (y-x)
    rw [show 2*x+(y-x) = x+y by omega, show x+y+(y-x) = 2*y by omega] at h'
    omega
  · have h' := superadd hf (2*y) (x-y) (x-y)
    rw [show 2*y+(x-y) = x+y by omega, show x+y+(x-y) = 2*x by omega] at h'
    omega

theorem four (hf : Convex f) (a b c d : Nat) :
    4 * f (a+b+c+d) ≤ f (4*a) + f (4*b) + f (4*c) + f (4*d) := by
  have h := midpoint hf (a+b) (c+d)
  have l := midpoint hf (2*a) (2*b)
  have r := midpoint hf (2*c) (2*d)
  rw [show a+b+(c+d) = a+b+c+d by omega, Nat.mul_add, Nat.mul_add] at h
  rw [show 2*(2*a) = 4*a by omega, show 2*(2*b) = 4*b by omega] at l
  rw [show 2*(2*c) = 4*c by omega, show 2*(2*d) = 4*d by omega] at r
  omega

theorem mass_add (xs : List α) (u v : α → Nat) :
    Mass xs (fun i => u i + v i) = Mass xs u + Mass xs v := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [Mass, List.map_cons, List.sum_cons] at *
    omega

theorem lin_bound (xs : List α) (x y z : α → Int) (c : Int)
    (pt : ∀ i, x i ≤ c * y i + z i) :
    Cost xs x ≤ c * Cost xs y + Cost xs z := by
  induction xs with
  | nil => simp [Cost]
  | cons i is ih =>
    simp only [Cost, List.map_cons, List.sum_cons] at *
    rw [Int.mul_add]
    have := pt i
    omega

theorem compress (hf : Convex f) (xs : List α) (a : Nat) (u : α → Nat) :
    Cost xs (fun i => f (a+u i)) ≤
    ((xs.length : Int)-1) * f a + f (a+Mass xs u) := by
  induction xs with
  | nil => simp [Cost, Mass]
           omega
  | cons i is ih =>
    have h := superadd hf a (u i) (Mass is u)
    rw [Nat.add_assoc] at h
    simp only [Cost, Mass, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_succ] at *
    rw [Int.sub_mul] at ih
    rw [show (is.length : Int)+1-1 = (is.length : Int) by omega]
    simp only [Int.one_mul] at ih
    omega

-- B and C are line counts, D is a point count. A counts constant masks.
theorem intact (hf : Convex f) (is : List α) (js : List β) (hj : 0 < js.length)
    (a : Nat) (u : α → Nat) (v : β → Nat) (d : α → β → Nat) :
    Cost is (fun i => Cost js (fun j => f (a + u i + (v j + d i j)))) ≤
      ((js.length : Int)-1) * (((is.length : Int)-1) * f a + f (a+Mass is u)) +
      (((is.length : Int)-1) * f (a+Mass js v) +
        f (a + Mass is u + Mass js v + Mass is (fun i => Mass js (d i)))) := by
  let D := fun i => Mass js (d i)
  have first := compress hf is a u
  have second := compress hf is (a + Mass js v) (fun i => u i + D i)
  rw [mass_add, show a + Mass js v + (Mass is u + Mass is D) =
    a + Mass is u + Mass js v + Mass is D by omega] at second
  have h := lin_bound is
    (fun i => Cost js (fun j => f (a + u i + (v j + d i j))))
    (fun i => f (a + u i)) (fun i => f (a + Mass js v + (u i + D i)))
    ((js.length : Int)-1) (by
      intro i
      have t := compress hf js (a+u i) (fun j => v j + d i j)
      rw [mass_add, show a + u i + (Mass js v + Mass js (d i)) =
        a + Mass js v + (u i + D i) by dsimp [D]; omega] at t
      exact t)
  exact Int.le_trans h (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left first (by omega)) second)

def removed (is : List α) (js : List β) (cut : α → β → Bool) : Int :=
  Cost is (fun i => Cost js (fun j => if cut i j then 1 else 0))

theorem deletion (is : List α) (js : List β) (cut : α → β → Bool)
    (g : α → β → Int) (base : Int) (hg : ∀ i j, base ≤ g i j) :
    Cost is (fun i => Cost js (fun j => if cut i j then 0 else g i j)) ≤
      (-base) * removed is js cut + Cost is (fun i => Cost js (g i)) := by
  unfold removed
  apply lin_bound
  intro i
  apply lin_bound
  intro j
  have := hg i j
  cases h : cut i j <;> simp <;> omega

/-- Four times the actual remaining cost is at most four times the
    expression G_f of II.5. Cuts are arbitrary and need not be distinct
    from the most heavily covered points. -/
theorem anchor_bound (hf : Convex f) (mono : ∀ x y, x ≤ y → f x ≤ f y)
    (is : List α) (js : List β) (hj : 0 < js.length)
    (a : Nat) (ha : 0 ≤ f a)
    (u : α → Nat) (v : β → Nat) (d : α → β → Nat)
    (cut : α → β → Bool) (hc : 1 ≤ removed is js cut) :
    let b := Mass is u
    let c := Mass js v
    let e := Mass is (fun i => Mass js (d i))
    let r := (is.length : Int)-1
    let s := (js.length : Int)-1
    4 * Cost is (fun i => Cost js (fun j =>
      if cut i j then 0 else f (a + u i + (v j + d i j)))) ≤
      4 * ((r*s-1) * f a + s * f (a+b) + r * f (a+c)) +
        f (4*a) + f (4*b) + f (4*c) + f (4*e) := by
  intro b c e r s
  have del := deletion is js cut (fun i j => f (a + u i + (v j + d i j)))
    (f a) (fun i j => mono _ _ (by omega))
  have saving := Int.mul_le_mul_of_nonneg_left hc ha
  rw [Int.mul_one] at saving
  rw [Int.neg_mul] at del
  dsimp only at del
  have rect := intact hf is js hj a u v d
  have last := four hf a b c e
  have id : s * (r * f a + f (a+b)) + (r * f (a+c) + f (a+b+c+e)) =
      (r*s-1) * f a + s * f (a+b) + r * f (a+c) + f (a+b+c+e) + f a := by
    grind only
  change _ ≤ s * (r * f a + f (a+b)) + (r * f (a+c) + f (a+b+c+e)) at rect
  rw [id] at rect
  clear id
  omega

#print axioms OddCover.Rect.anchor_bound
end OddCover.Rect
