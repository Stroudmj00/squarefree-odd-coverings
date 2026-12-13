import Audit.Comparison

/-! A directed integer enclosure of one diagonal step in both parts.
The rounded difference is allowed to be smaller than the true one. -/
namespace OddCover.Intervals
open OddCover.Slope OddCover.PrimeStep OddCover.Recursion
set_option maxHeartbeats 800000

def scaled (p t x : Nat) (s u v : Rat) : Rat :=
  if x < t then
    u + max ((v-u)/((p : Rat)-x)) ((v-u)/((p : Rat)-t) - ((t : Rat)-x)*s/((p : Rat)-x))
  else
    u + (v-u+((x : Rat)-t)*s)/((p : Rat)-t)

theorem max_scale (a b s : Rat) (pos : 0 ≤ s) :
    s * max a b = max (s*a) (s*b) := by
  rcases (Rat.le_total : a ≤ b ∨ b ≤ a) with h|h
  · have := Rat.mul_le_mul_of_nonneg_left h pos
    simp only [Rat.max_def,if_pos h,if_pos this]
  have := Rat.mul_le_mul_of_nonneg_left h pos
  rw [Rat.max_def,Rat.max_def]
  split <;> split <;> grind only

theorem scale_identity (p t x : Nat) (s u v : Rat) (hs : 0 ≤ s) :
    s * step p t x u (v-u) = scaled p t x s (s*u) (s*v) := by
  unfold step scaled
  simp only [Rat.natCast_lt_natCast]
  split
  · have mul (a b : Rat) : s*(u+max a b) = s*u+max (s*a) (s*b) := by
      rw [← max_scale a b s hs]
      grind only
    rw [mul]
    simp only [Rat.div_def]
    congr 2 <;> grind only
  · simp only [Rat.div_def]; grind only

theorem blend_mono {r u v U V : Rat} (lo : 0 ≤ r) (hi : r ≤ 1)
    (a : u ≤ U) (b : v ≤ V) :
    u + (v-u)*r ≤ U + (V-U)*r := by
  have l := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 1-r by grind)
  have h := Rat.mul_le_mul_of_nonneg_right b lo
  have e (x y : Rat) : x + (y-x)*r = x*(1-r)+y*r := by grind only
  rw [e,e]
  grind only

theorem scaled_mono {p t : Nat} (ht : t < p) (x : Nat) (s : Rat)
    {u v U V : Rat} (a : u ≤ U) (b : v ≤ V) :
    scaled p t x s u v ≤ scaled p t x s U V := by
  have g := gap_one ht
  have first := blend_mono (Rat.le_of_lt (Rat.inv_pos.mpr (by grind))) (inv_unit g) a b
  unfold scaled
  split
  · next h =>
    have g' := gap_one (show x < p by omega)
    have second := blend_mono (Rat.le_of_lt (Rat.inv_pos.mpr (by grind))) (inv_unit g') a b
    simp only [Rat.div_def,Rat.max_def]
    split <;> split <;> grind
  · simp only [Rat.div_def]; grind

def up (a b : Int) : Int := -((-a) / b)

theorem floor_le (a b : Int) (pos : 0 < b) : ((a/b : Int) : Rat) ≤ (a : Rat) / b := by
  have h := Rat.intCast_le_intCast.mpr (Int.ediv_mul_le a (by omega : b ≠ 0))
  rw [Rat.intCast_mul] at h
  have p : 0 < (b : Rat) := Rat.intCast_lt_intCast.mpr pos
  rw [← Rat.not_lt,Rat.div_lt_iff p]
  exact Rat.not_lt.mpr h

theorem le_ceil (a b : Int) (pos : 0 < b) : (a : Rat)/b ≤ (up a b : Rat) := by
  have h := Rat.intCast_le_intCast.mpr (Int.ediv_mul_le (-a) (by omega : b ≠ 0))
  rw [Rat.intCast_mul,Rat.intCast_neg] at h
  have p : 0 < (b : Rat) := Rat.intCast_lt_intCast.mpr pos
  rw [← Rat.not_lt,Rat.lt_div_iff p,up,Rat.intCast_neg]
  grind

def top (p t x : Nat) (s a b : Int) :=
  if x < t then a + max (up (b-a) ((p : Int)-x))
    (up (b-a) ((p : Int)-t) - (((t : Int)-x)*s)/((p : Int)-x))
  else a + up (b-a+((x : Int)-t)*s) ((p : Int)-t)

def bottom (p t x : Nat) (s a b : Int) :=
  if x < t then a + max ((b-a)/((p : Int)-x))
    ((b-a)/((p : Int)-t) - up (((t : Int)-x)*s) ((p : Int)-x))
  else a + (b-a+((x : Int)-t)*s)/((p : Int)-t)

theorem max_cast (a b : Int) : ((max a b : Int) : Rat) = max (a : Rat) b := by
  simp only [Int.max_def,Rat.max_def,Rat.intCast_le_intCast]
  split <;> rfl

theorem directed {p t : Nat} (ht : t < p) (x : Nat) (s a b : Int) :
    (bottom p t x s a b : Rat) ≤ scaled p t x s a b ∧
      scaled p t x s a b ≤ (top p t x s a b : Rat) := by
  have z : (0 : Int) < (p : Int)-t := by omega
  unfold scaled top bottom
  split
  · next h =>
    have y : (0 : Int) < (p : Int)-x := by omega
    have a1 := floor_le (b-a) _ y
    have a2 := floor_le (b-a) _ z
    have a3 := floor_le (((t : Int)-x)*s) _ y
    have b1 := le_ceil (b-a) _ y
    have b2 := le_ceil (b-a) _ z
    have b3 := le_ceil (((t : Int)-x)*s) _ y
    simp only [Rat.intCast_add,max_cast,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
      at a1 a2 a3 b1 b2 b3 ⊢
    constructor <;> simp only [Rat.max_def] <;> split <;> split <;> grind
  · have a1 := floor_le (b-a+((x : Int)-t)*s) _ z
    have b1 := le_ceil (b-a+((x : Int)-t)*s) _ z
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast] at a1 b1 ⊢
    exact ⟨Rat.add_le_add_left.mpr a1,Rat.add_le_add_left.mpr b1⟩


def Encloses (s lo hi : Int) (v : Rat) : Prop :=
  (lo : Rat) ≤ s*v ∧ (s : Rat)*v ≤ hi

theorem enclosure {p t : Nat} (ht : t < p) (x : Nat) {s a b A B : Int}
    (pos : 0 ≤ s) {u v : Rat} (left : Encloses s a A u) (right : Encloses s b B v) :
    Encloses s (bottom p t x s a b) (top p t x s A B) (step p t x u (v-u)) := by
  have hs : (0 : Rat) ≤ s := Rat.intCast_le_intCast.mpr pos
  unfold Encloses
  rw [scale_identity _ _ _ _ _ _ hs]
  exact ⟨Rat.le_trans (directed ht x s a b).1 (scaled_mono ht x _ left.1 right.1),
    Rat.le_trans (scaled_mono ht x _ left.2 right.2) (directed ht x s A B).2⟩

/-- In the high range use a cubic with its argument normalized by P. -/
structure Coeff where
  a : Rat
  b : Rat
  c : Rat

def eval (k : Coeff) (P x : Rat) := k.a*x - k.b + k.c*(x/P)^3

def advance (k : Coeff) (p t : Nat) : Coeff :=
  let h := (p : Rat)-t
  ⟨k.a+(k.a+1)/h,k.b+(t : Rat)/h,k.c+(7*k.c)/h⟩

theorem eval_advance (k : Coeff) (p t x : Nat) (P : Rat) (above : t ≤ x) :
    eval (advance k p t) P x = step p t x (eval k P x)
      (eval k P (x+x : Nat) - eval k P x) := by
  have h := Rat.natCast_le_natCast.mpr above
  unfold step
  rw [if_neg (Rat.not_lt.mpr h), Rat.natCast_add]
  simp only [eval,advance,Rat.div_def]
  grind only

def coefficients (j : Nat) (t : Nat → Nat) : List Nat → Coeff
  | [] => ⟨0,0,3*((2^j : Nat) : Rat)⟩
  | p::ps => advance (coefficients j t ps) p (t p)

theorem initial (P x : Rat) (pos : 0 < P) :
    3 / P^2 * x^3 = 3*P*(x/P)^3 := by
  have h := Rat.mul_inv_cancel P (by grind)
  have sq : 0 < P^2 := by have := Rat.mul_pos pos pos; grind only
  have e := Rat.mul_inv_cancel (P^2) (by grind)
  have i : P^2 * (P⁻¹)^2 = 1 := by
    rw [show P^2*(P⁻¹)^2 = (P*P⁻¹)^2 by grind only,h]
    grind only
  have eq : (P^2)⁻¹ = (P⁻¹)^2 := by
    have hi : (P^2)⁻¹ * (P^2 * (P⁻¹)^2) = (P^2*(P^2)⁻¹) * (P⁻¹)^2 := by grind only
    rw [i,e] at hi
    grind only
  rw [Rat.div_def,Rat.div_def,eq]
  have hi : 3*P*(x*P⁻¹)^3 = 3*(P*P⁻¹)*(P⁻¹)^2*x^3 := by grind only
  rw [hi,h]
  grind only

theorem large_exact (j : Nat) (t : Nat → Nat) (ps : List Nat)
    (ht : ∀ p ∈ ps, t p ≤ 2^j) (x : Nat) (large : 2^j ≤ x) :
    diagonal j t ps x = eval (coefficients j t ps) (↑(2^j : Nat)) x := by
  induction ps generalizing x with
  | nil =>
    have z := initial ((2^j : Nat) : Rat) x (Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide)))
    dsimp only [diagonal,eval,coefficients]
    grind only
  | cons p ps ih =>
    have a := Nat.le_trans (ht p List.mem_cons_self) large
    have h : ∀ q ∈ ps, t q ≤ 2^j := fun _ mem => ht _ (List.mem_cons_of_mem _ mem)
    rw [diagonal,coefficients,eval_advance _ _ _ _ _ a,ih h x large,ih h _ (by omega)]

#print axioms OddCover.Intervals.enclosure
#print axioms OddCover.Intervals.large_exact
end OddCover.Intervals
