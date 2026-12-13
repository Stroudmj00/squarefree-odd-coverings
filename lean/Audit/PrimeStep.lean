import Std

/-!
I.1 and the necessity direction of I.2 over rational costs.
Each member of ds is the vector of extra rows on one free digit.
The total of these vectors may be strictly below capacity B.
-/
namespace OddCover.PrimeStep
variable {ι : Type}
abbrev Vec (ι : Type) := ι → Nat

def total : List (Vec ι) → Vec ι
  | [] => fun _ => 0
  | d :: ds => fun j => d j + total ds j

def gain (F : Vec ι → Rat) (a d : Vec ι) : Rat :=
  F (fun j => a j + d j) - F a

def MonotoneCost (F : Vec ι → Rat) : Prop :=
  ∀ a b, (∀ j, a j ≤ b j) → F a ≤ F b

def IncreasingDifferences (F : Vec ι → Rat) : Prop :=
  ∀ a b d, (∀ j, a j ≤ b j) → gain F a d ≤ gain F b d

theorem combine (F : Vec ι → Rat) (idiff : IncreasingDifferences F)
    (a d e : Vec ι) :
    gain F a d + gain F a e ≤ gain F a (fun j => d j + e j) := by
  have h := idiff a (fun j => a j + d j) e (fun j => Nat.le_add_right _ _)
  unfold gain at *
  simp only [Nat.add_assoc] at *
  grind only

theorem free_digits (F : Vec ι → Rat) (idiff : IncreasingDifferences F)
    (a : Vec ι) (ds : List (Vec ι))
    (covers : ∀ d ∈ ds, 1 ≤ F (fun j => a j + d j)) :
    (ds.length : Rat) * (1 - F a) ≤ gain F a (total ds) := by
  induction ds with
  | nil =>
    simp only [List.length_nil, total, gain, Nat.add_zero]
    change (0:Rat) * _ ≤ _
    grind only
  | cons d ds ih =>
    have rest := ih (fun e he => covers e (by simp [he]))
    have hd : 1 - F a ≤ gain F a d := by
      have h := covers d (by simp)
      unfold gain
      grind only
    have comb := combine F idiff a d (total ds)
    simp only [List.length_cons, Rat.natCast_add, total]
    have one : ((1:Nat):Rat) = 1 := rfl
    rw [one, Rat.add_mul]
    grind only

/-- Undivided form of I.1 when the current cost falls short of one. -/
theorem deficit (F : Vec ι → Rat) (mono : MonotoneCost F)
    (idiff : IncreasingDifferences F) (a b : Vec ι) (ds : List (Vec ι))
    (subset : ∀ j, total ds j ≤ b j)
    (covers : ∀ d ∈ ds, 1 ≤ F (fun j => a j + d j))
    (n : Rat) (size : n ≤ (ds.length : Rat)) (small : F a < 1) :
    n * (1 - F a) ≤ gain F a b := by
  have h := mono (fun j => a j + total ds j) (fun j => a j + b j)
    (fun j => Nat.add_le_add_left (subset j) (a j))
  have g : gain F a (total ds) ≤ gain F a b := by unfold gain; grind only
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right size (show 0 ≤ 1-F a by grind))
    (Rat.le_trans (free_digits F idiff a ds covers) g)

def step (q t x u delta : Rat) : Rat :=
  if x < t then
    u + max (delta / (q-x)) (delta / (q-t) - (t-x)/(q-x))
  else u + (delta+x-t)/(q-t)

private theorem div_lower (a b c : Rat) (hc : 0 < c) (h : c*a ≤ b) :
    a ≤ b / c := by
  rw [← Rat.not_lt, Rat.div_lt_iff' hc]
  grind only

theorem threshold (q t x u delta : Rat) (ht : t < q)
    (hu : 0 ≤ u) (hd : 0 ≤ delta)
    (h : u < 1 → (q-x)*(1-u) ≤ delta) : 1 ≤ step q t x u delta := by
  unfold step
  split
  · next hx =>
      have need : (q-x)*(1-u) ≤ delta := by
        by_cases low : u < 1
        · exact h low
        · have z := Rat.mul_nonneg (show 0 ≤ q-x by grind) (show 0 ≤ u-1 by grind)
          have e : (q-x)*(1-u) = -((q-x)*(u-1)) := by grind only
          grind only
      have := div_lower (1-u) delta (q-x) (by grind) need
      rw [Rat.max_def]
      split <;> grind only
  · next hx =>
      have need : (q-t)*(1-u) ≤ delta+x-t := by
        by_cases low : u < 1
        · have a := h low
          have b := Rat.mul_nonneg (show 0 ≤ x-t by grind) hu
          have e : (q-t)*(1-u) = (q-x)*(1-u) + x-t - (x-t)*u := by grind only
          grind only
        · have z := Rat.mul_nonneg (show 0 ≤ q-t by grind) (show 0 ≤ u-1 by grind)
          have e : (q-t)*(1-u) = -((q-t)*(u-1)) := by grind only
          grind only
      have := div_lower (1-u) (delta+x-t) (q-t) (by grind) need
      grind only

theorem one_prime (F : Vec ι → Rat) (mono : MonotoneCost F)
    (idiff : IncreasingDifferences F) (a b : Vec ι) (ds : List (Vec ι))
    (subset : ∀ j, total ds j ≤ b j)
    (covers : ∀ d ∈ ds, 1 ≤ F (fun j => a j + d j))
    (q t x : Rat) (ht : t < q) (size : q-x ≤ (ds.length : Rat)) (pos : 0 ≤ F a) :
    1 ≤ step q t x (F a) (gain F a b) := by
  have hd : 0 ≤ gain F a b := (Rat.le_iff_sub_nonneg _ _).mp
    (mono a (fun j => a j + b j) (fun j => Nat.le_add_right _ _))
  exact threshold q t x (F a) (gain F a b) ht pos hd
    (deficit F mono idiff a b ds subset covers (q-x) size)

#print axioms OddCover.PrimeStep.one_prime
end OddCover.PrimeStep
