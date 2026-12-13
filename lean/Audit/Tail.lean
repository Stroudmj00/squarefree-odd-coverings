import Std

/-!
A finite rational replacement for the analytic estimates in I.1.
If x positions at q are occupied, u = x/q, a = Phi(A), b = Delta/q.
The premise for a < 1 and u < 1 is (I.1) after multiplication by
the positive denominator. The tail can therefore be built from
a + (3/2)b + 2u^3 instead of a probability distribution.
-/
namespace OddCover.Tail

theorem cube_support (u : Rat) (hu : 0 ≤ u) : 3*u - 1 ≤ 4*u^3 := by
  have hs : 0 ≤ (2*u-1)*(2*u-1) := by
    rcases Rat.nonneg_total (2*u-1) with h|h
    · exact Rat.mul_nonneg h h
    · have t := Rat.mul_nonneg h h
      grind
  have h := Rat.mul_nonneg hs (show 0 ≤ u+1 by grind)
  have he : (2*u-1)*(2*u-1)*(u+1) = 4*u^3-(3*u-1) := by grind
  rw [he] at h
  grind

theorem cubic_gate (u a b : Rat) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (free : u < 1 → a < 1 → (1-u)*(1-a) ≤ b) :
    2 ≤ 2*a + 3*b + 4*u^3 := by
  have hn := Rat.pow_nonneg (n:=3) hu
  have hc := cube_support u hu
  by_cases h : a < 1
  · by_cases k : u < 1
    · have step := free k h
      have m := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ 1-a by grind)
      have n := Rat.mul_nonneg hn ha
      have h1 : (3*u-1)*(1-a) + 3*((1-u)*(1-a)) = 2-2*a := by grind only
      have h2 : 4*u^3*(1-a) + 4*(u^3 * a) = 4*u^3 := by grind only
      grind only
    · grind only
  · grind only

-- s = 1/q and x is the diagonal capacity. The new coefficient is
-- K*(1+21*s/2) + 2*s^3. The identity is scaled to avoid division.
theorem diagonal_update (K x s : Rat) :
    2*(K*x^3) + 3*((K*(2*x)^3 - K*x^3)*s) + 4*(x*s)^3 =
      ((2+21*s)*K + 4*s^3) * x^3 := by grind only

-- An algebraic majorant replaces the exponential in the dyadic estimate.
def P (x : Rat) : Rat := 6 + 6*x + 3*x^2 + 2*x^3

theorem grow (x u : Rat) (hx : 0 ≤ x) (hu : 0 ≤ u) (cap : 20*x ≤ 21) :
    (1+u)*P x ≤ P (x+u) := by
  have t := Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n:=2) hx) hu)
    (show 0 ≤ 3-2*x by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 3+6*x by grind) (Rat.pow_nonneg (n:=2) hu)
  have c := Rat.pow_nonneg (n:=3) hu
  have eq : P (x+u) - (1+u)*P x =
      x^2*u*(3-2*x) + (3+6*x)*u^2 + 2*u^3 := by unfold P; grind only
  rw [Rat.le_iff_sub_nonneg, eq]
  grind only

theorem capped (x : Rat) (hx : 0 ≤ x) (h : 20*x ≤ 21) : P x ≤ 18 := by
  have s := Rat.pow_nonneg (n:=2) hx
  have t := Rat.mul_le_mul_of_nonneg_right h hx
  have u := Rat.mul_le_mul_of_nonneg_right h s
  have e1 : 20*x*x = 20*x^2 := by grind only
  have e2 : 20*x*x^2 = 20*x^3 := by grind only
  unfold P
  grind only

private theorem sum_nonneg (us : List Rat) (pos : ∀ u ∈ us, 0 ≤ u) : 0 ≤ us.sum := by
  induction us with
  | nil => exact Rat.le_refl
  | cons u us ih =>
    exact Rat.add_nonneg (pos u (by simp)) (ih (fun v hv => pos v (by simp [hv])))

def growth : List Rat → Rat
  | [] => 1
  | u :: us => (1+u) * growth us

theorem product_majorant (us : List Rat) (pos : ∀ u ∈ us, 0 ≤ u)
    (cap : 20*us.sum ≤ 21) :
    6 * growth us ≤ P us.sum := by
  induction us with
  | nil => simp [P, growth] <;> grind only
  | cons u us ih =>
    have hu := pos u (by simp)
    have htail : ∀ v ∈ us, 0 ≤ v := fun v hv => pos v (by simp [hv])
    rw [List.sum_cons] at cap
    have hcap : 20*us.sum ≤ 21 := by grind only
    have a := Rat.mul_le_mul_of_nonneg_left (ih htail hcap) (show 0 ≤ 1+u by grind)
    have b := grow us.sum u (sum_nonneg us htail) hu hcap
    rw [growth, List.sum_cons, Rat.add_comm u]
    have eq (z : Rat) : 6*((1+u)*z) = (1+u)*(6*z) := by grind only
    rw [eq]
    exact Rat.le_trans a b

/-- In one dyadic block use u = 21/(2r) for each prime r in the block. -/
theorem block_product (us : List Rat) (pos : ∀ u ∈ us, 0 ≤ u)
    (cap : 20*us.sum ≤ 21) : growth us ≤ 3 := by
  have h := Rat.le_trans (product_majorant us pos cap)
    (capped us.sum (sum_nonneg us pos) cap)
  grind only

/-- With n² as the normalization, the next block's contribution is
    divided by four. A finite backwards induction can start at zero. -/
theorem block_step (charge growth rest : Rat) (hc : 20*charge ≤ 12)
    (hg : growth ≤ 3) (hp : 0 ≤ growth) (hr : rest ≤ 3) :
    4*charge + growth*rest ≤ 4*3 := by
  have h := Rat.mul_le_mul_of_nonneg_left hr hp
  grind only

#print axioms OddCover.Tail.cubic_gate
#print axioms OddCover.Tail.block_product
end OddCover.Tail
