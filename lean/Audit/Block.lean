import Audit.PrimeCount

/-! Normalize a dyadic block by the square of its left endpoint. -/
namespace OddCover.Dyadic
open OddCover.Tail OddCover.Recursion OddCover.Slope
set_option maxHeartbeats 700000

theorem cancel {a b n : Rat} (pos : 0 < n) (h : a*n ≤ b*n) : a ≤ b := by
  rw [← Rat.not_lt]
  intro gt
  exact (Rat.not_lt.mpr h) (Rat.mul_lt_mul_of_pos_right gt pos)

theorem prices {n p : Nat} (lo : n < p) :
    0 ≤ weight p ∧ 0 ≤ charge p ∧
    20 * weight p * (n : Rat) ≤ 210 ∧
    20 * charge p * (n : Rat)^3 ≤ 40 := by
  have h := Rat.natCast_lt_natCast.mpr lo
  have nn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have pos : (0 : Rat) < (p : Rat) := by grind
  have ip := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have inv := Rat.mul_inv_cancel (p : Rat) (by grind)
  have w : weight p * 2 = 21*(p : Rat)⁻¹ := Rat.div_mul_cancel (by grind)
  have w0 : 0 ≤ weight p := by grind only
  have c0 : 0 ≤ charge p := Rat.mul_nonneg (by grind) (Rat.pow_nonneg ip)
  refine ⟨w0,c0,?_,?_⟩
  · have e : 20 * weight p * (p : Rat) = 210 := by
      have id : 20 * weight p * (p : Rat) = 10 * (weight p*2) * (p : Rat) := by grind only
      rw [id,w]
      have eq : 10*(21*(p : Rat)⁻¹)*(p : Rat) = 210*((p : Rat)*(p : Rat)⁻¹) := by grind only
      rw [eq,inv,Rat.mul_one]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) (by grind)) (by rw [e]; exact Rat.le_refl)
  · have e : 20 * charge p * (p : Rat)^3 = 40 := by
      unfold charge
      have eq : 20 * (2*((p : Rat)⁻¹)^3)*(p : Rat)^3 = 40*((p : Rat)*(p : Rat)⁻¹)^3 := by grind only
      rw [eq,inv]
      grind only
    have le := Rat.le_of_lt h
    have pair := product nn nn le le
    have tr := product (Rat.mul_nonneg nn nn) nn pair le
    have cube : (n : Rat)^3 ≤ (p : Rat)^3 := by grind only
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left cube (by grind)) (by rw [e]; exact Rat.le_refl)

theorem sum_bound (ps : List Nat) (f : Nat → Rat) (a b : Rat)
    (cap : ∀ p ∈ ps, 20 * f p * a ≤ b) :
    20 * (ps.map f).sum * a ≤ b * (ps.length : Rat) := by
  induction ps with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil]; change 20*0*a ≤ b*0; grind only
  | cons p ps ih =>
    have h := ih (fun _ mem => cap _ (List.mem_cons_of_mem _ mem))
    have z := cap p List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add]
    change _ ≤ b * ((ps.length : Rat) + 1)
    have id (u v : Rat) : 20*(u+v)*a = 20*u*a + 20*v*a := by grind only
    rw [id]
    grind only

def multiplier (ps : List Nat) := growth (ps.map weight)

theorem coefficient_append (ps qs : List Nat) :
    coefficient (ps ++ qs) = coefficient ps + multiplier ps * coefficient qs := by
  induction ps with
  | nil => simp [multiplier,growth,coefficient] <;> grind
  | cons p ps ih =>
    rw [List.cons_append,coefficient,coefficient,ih,
      show multiplier (p::ps) = (1+weight p)*multiplier ps by rfl]
    grind only

theorem block_majorant {n : Nat} {ps : List Nat} (lo : ∀ p ∈ ps, n < p) :
    1 ≤ multiplier ps ∧ 0 ≤ (ps.map charge).sum ∧
      coefficient ps ≤ multiplier ps * (ps.map charge).sum := by
  induction ps with
  | nil => simp [multiplier,growth,coefficient] <;> grind
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := ih (fun _ mem => lo _ (List.mem_cons_of_mem _ mem))
    obtain ⟨w,z,_⟩ := prices (lo p List.mem_cons_self)
    have m := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ 1+weight p by grind)
    have prod : 1 ≤ (1+weight p)*multiplier ps := by grind
    rw [show multiplier (p::ps) = (1+weight p)*multiplier ps by rfl,
      List.map_cons,List.sum_cons,coefficient]
    refine ⟨prod,Rat.add_nonneg z b,?_⟩
    have major := Rat.mul_le_mul_of_nonneg_left c (show 0 ≤ 1+weight p by grind)
    have h := Rat.mul_le_mul_of_nonneg_right prod z
    have id (x y s t : Rat) : x*y*(s+t) = x*y*s + x*(y*t) := by grind only
    rw [id]
    grind only

theorem block_bounds {j : Nat} {ps : List Nat} (hj : 20 ≤ j) (block : Block (2^j) ps) :
    0 ≤ multiplier ps ∧ multiplier ps ≤ 3 ∧ 20*(coefficient ps * ((2^j : Nat) : Rat)^2) ≤ 12 := by
  let n := 2^j
  have nz : 0 < n := Nat.pow_pos (by decide)
  have np : (0 : Rat) < n := Rat.natCast_lt_natCast.mpr nz
  have count := prime_count block
  have sz := Nat.mul_le_mul_right ps.length hj
  have cap : 10*ps.length ≤ n := by unfold n; omega
  have small := Rat.natCast_le_natCast.mpr cap
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at small
  have lo : ∀ p ∈ ps, n < p := fun _ h => (block.2.2 _ h).1
  obtain ⟨one,nonneg,major⟩ := block_majorant lo
  have wc := sum_bound ps weight (n : Rat) 210 (fun _ h => (prices (lo _ h)).2.2.1)
  have wt : 20*(ps.map weight).sum ≤ 21 := cancel np (by grind only)
  have bound : multiplier ps ≤ 3 := by
    apply block_product _ _ wt
    intro u hu
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hu
    exact (prices (lo _ mem)).1
  refine ⟨by grind,bound,?_⟩
  have cc := sum_bound ps charge ((n : Rat)^3) 40 (fun _ h => (prices (lo _ h)).2.2.2)
  have sum : 20*(ps.map charge).sum * (n : Rat)^2 ≤ 4 := by
    apply cancel np
    rw [Rat.mul_assoc,← Rat.pow_succ]
    grind only
  have m := Rat.le_trans major (Rat.mul_le_mul_of_nonneg_right bound nonneg)
  have z := Rat.mul_le_mul_of_nonneg_right m (Rat.pow_nonneg (n:=2) (Rat.le_of_lt np))
  change 20*(coefficient ps * (n : Rat)^2) ≤ 12
  grind only
end OddCover.Dyadic
