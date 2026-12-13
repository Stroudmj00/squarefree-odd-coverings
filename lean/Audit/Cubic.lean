import Audit.Finite
import Audit.Tail

/-! Backward construction of the large-prime cost on any finite list.
The weighting is a rational two-point average, so no assumption about
an infinite probability distribution is needed. -/
namespace OddCover.Recursion
open OddCover.Slope OddCover.PrimeStep OddCover.Tail
set_option maxHeartbeats 700000

variable {F G : Counts → Rat} {M k p : Nat}

theorem plus_shape (a : Shape F) (b : Shape G) : Shape (fun n => F n + G n) := by
  constructor
  · intro u v le
    have := a.mono u v le
    have := b.mono u v le
    dsimp only
    grind only
  intro u v d le
  have := a.inc u v d le
  have := b.inc u v d le
  unfold gain at *
  grind only

def cubeAt (p : Nat) (c : Rat) (n : Counts) := c*((n p : Rat)^3)

theorem cube_shape (p : Nat) {c : Rat} (hc : 0 ≤ c) : Shape (cubeAt p c) := by
  have mono {a b : Nat} (le : a ≤ b) : (a : Rat)^2 ≤ (b : Rat)^2 := by
    have h := Rat.natCast_le_natCast.mpr le
    have z := product Rat.natCast_nonneg Rat.natCast_nonneg h h
    grind only
  constructor
  · intro u v le
    have z := product (Rat.pow_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg
      (mono (le p)) (Rat.natCast_le_natCast.mpr (le p))
    unfold cubeAt
    apply Rat.mul_le_mul_of_nonneg_left _ hc
    grind only
  intro u v d le
  have one := Rat.mul_le_mul_of_nonneg_right (mono (le p))
    (show 0 ≤ (d p : Rat) from Rat.natCast_nonneg)
  have two := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (le p))
    (show 0 ≤ (d p : Rat)^2 from Rat.pow_nonneg Rat.natCast_nonneg)
  have cmp : ((u p : Rat)+d p)^3 - (u p : Rat)^3 ≤ ((v p : Rat)+d p)^3 - (v p : Rat)^3 := by
    have eq (a b : Rat) : (a+b)^3-a^3 = 3*(a^2*b)+3*(a*b^2)+b^3 := by grind only
    rw [eq,eq]
    grind only
  have z := Rat.mul_le_mul_of_nonneg_left cmp hc
  simp only [gain,cubeAt,Rat.natCast_add]
  grind only

def avg (p : Nat) : Rat := (3*(p : Rat)⁻¹)/2

theorem avg_bounds (hp : IsOddPrime p) : 0 ≤ avg p ∧ avg p ≤ 1 := by
  have gt := hp.1
  have h : (2 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (show 2 ≤ p by omega)
  have pos := Rat.inv_pos.mpr (show (0 : Rat) < p by grind)
  have mul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pos)
  have inv := Rat.mul_inv_cancel (p : Rat) (by grind)
  unfold avg
  have q := Rat.div_mul_cancel (a := 3*(p : Rat)⁻¹) (b := 2) (by grind)
  constructor <;> grind only

def cubic (p : Nat) (F : Counts → Rat) (n : Counts) : Rat :=
  blend (avg p) 0 (fun m => F (without p m))
    (fun m => F (add (without p m) (withPrime p m))) n +
    cubeAt p (2*((p : Rat)⁻¹)^3) n

theorem cubic_shape (hp : IsOddPrime p) (hf : Shape F) : Shape (cubic p F) := by
  have h := hp.1
  have pos : 0 < (p : Rat) := Rat.natCast_lt_natCast.mpr (show 0 < p by omega)
  have a := linear_without p
  have b := linear_with p
  have bd := avg_bounds hp
  exact plus_shape (blend_shape (pullback a hf) (pullback (linear_sum a b) hf) bd.1 bd.2 0)
    (cube_shape p (Rat.mul_nonneg (by grind) (Rat.pow_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)))))

theorem cubic_identity (p : Nat) (F : Counts → Rat) (n : Counts) :
    2 * cubic p F n = 2 * F (without p n) +
      3 * (gain F (without p n) (withPrime p n) * (p : Rat)⁻¹) +
      4 * ((n p : Rat)*(p : Rat)⁻¹)^3 := by
  have eq : 2 * avg p = 3*(p : Rat)⁻¹ := by
    unfold avg
    rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  change 2 * cubic p F n = 2 * F (without p n) +
    3 * ((F (add (without p n) (withPrime p n)) - F (without p n)) * (p : Rat)⁻¹) + _
  dsimp only [cubic,blend,cubeAt]
  have e (a b : Rat) : 2 * ((1-avg p)*a + avg p*b) = 2*a+3*((b-a)*(p : Rat)⁻¹) := by
    have z : 2 * ((1-avg p)*a + avg p*b) = 2*a + (2*avg p)*(b-a) := by grind only
    rw [z,eq]
    grind only
  have z := e (F (without p n)) (F (add (without p n) (withPrime p n)))
  grind only

theorem finite_cubic (hp : IsOddPrime p) (law : FiniteLaw M (k*p) F) :
    FiniteLaw M k (cubic p F) := by
  have gt := hp.1
  have pos : 0 < (p : Rat) := Rat.natCast_lt_natCast.mpr (show 0 < p by omega)
  have ip := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have dpos (n : Counts) : 0 ≤ gain F (without p n) (withPrime p n) * (p : Rat)⁻¹ :=
    Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp (law.mono _ _
      (fun j => Nat.le_add_right _ _))) ip
  refine ⟨cubic_shape hp law.toShape,?_,?_⟩
  · intro n
    have a := law.pos (without p n)
    have b := dpos n
    have c := Rat.pow_nonneg (n:=3) (Rat.mul_nonneg
      (show 0 ≤ (n p : Rat) from Rat.natCast_nonneg) ip)
    have z := cubic_identity p F n
    grind only
  intro R supp rows cov
  have h := cubic_gate ((counts R p : Rat)*(p : Rat)⁻¹) _ _
    (Rat.mul_nonneg Rat.natCast_nonneg ip) (law.pos (without p (counts R))) (dpos (counts R))
  have pre (a b x z : Rat) (defic : ((p : Rat)-x)*(1-a) ≤ b) (eq : z = b*(p : Rat)⁻¹) :
      (1-x*(p : Rat)⁻¹)*(1-a) ≤ z := by
    have cmp := Rat.mul_le_mul_of_nonneg_right defic ip
    have inv := Rat.mul_inv_cancel (p : Rat) (by grind)
    have identity : ((p : Rat)-x)*(1-a)*(p : Rat)⁻¹ =
        ((p : Rat)*(p : Rat)⁻¹-x*(p : Rat)⁻¹)*(1-a) := by grind only
    rwa [identity,inv,← eq] at cmp
  have pass := h (fun _ small => pre _ _ _ _ (finite_deficit hp law R supp rows cov small) rfl)
  rw [← cubic_identity] at pass
  grind only

#print axioms OddCover.Recursion.finite_cubic
end OddCover.Recursion
