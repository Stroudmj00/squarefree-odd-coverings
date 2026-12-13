import Audit.PrimeStep

/-! Finite differences in the pure count in (I.2). We use rational
arithmetic throughout. No differentiability assumption is required. -/
namespace OddCover.Slope
open OddCover.PrimeStep
set_option maxHeartbeats 600000

theorem product {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ab : a ≤ b) (cd : c ≤ d) : a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ab hc)
    (Rat.mul_le_mul_of_nonneg_left cd (Rat.le_trans ha ab))

theorem inv_diff (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    a⁻¹ - b⁻¹ = (b-a)*(a⁻¹*b⁻¹) := by
  have := Rat.mul_inv_cancel a (by grind)
  have := Rat.mul_inv_cancel b (by grind)
  grind only

theorem inv_anti {a b : Rat} (ha : 0 < a) (ab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  rw [Rat.le_iff_sub_nonneg, inv_diff a b ha hb]
  exact Rat.mul_nonneg (by grind) (Rat.mul_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr ha)) (Rat.le_of_lt (Rat.inv_pos.mpr hb)))

theorem inv_unit {a : Rat} (h : 1 ≤ a) : a⁻¹ ≤ 1 := by
  have eq : (1 : Rat)⁻¹ = 1 := by
    have := Rat.mul_inv_cancel 1 (by grind)
    grind only
  have := inv_anti (a := 1) (by grind) h
  rwa [eq] at this

theorem max_rewrite (d h b : Rat) (hh : 0 < h) (hb : h ≤ b) :
    max (d/b) (d/h-(b-h)/b) = d*h⁻¹ + min d h * (b⁻¹-h⁻¹) := by
  have ib := inv_anti hh hb
  have iq := Rat.mul_inv_cancel b (by grind)
  have ih := Rat.mul_inv_cancel h (by grind)
  have e : d/h-(b-h)/b = d*h⁻¹ + h*(b⁻¹-h⁻¹) := by
    rw [Rat.div_def, Rat.div_def]
    grind only
  rw [e, Rat.div_def,Rat.max_def,Rat.min_def]
  by_cases small : d ≤ h
  · have mul := Rat.mul_nonneg (show 0 ≤ h-d by grind) (show 0 ≤ h⁻¹-b⁻¹ by grind)
    have id : (h-d)*(h⁻¹-b⁻¹) = d*b⁻¹ - (d*h⁻¹+h*(b⁻¹-h⁻¹)) := by grind only
    rw [if_pos small]
    split <;> grind only
  · have mul := Rat.mul_nonneg (show 0 ≤ d-h by grind) (show 0 ≤ h⁻¹-b⁻¹ by grind)
    have id : (d-h)*(h⁻¹-b⁻¹) = d*h⁻¹+h*(b⁻¹-h⁻¹)-d*b⁻¹ := by grind only
    rw [if_neg small]
    split <;> grind only

theorem low (q t x u d : Rat) (ht : t < q) (hx : x ≤ t) :
    step q t x u d = u + (d*(q-t)⁻¹ + min d (q-t)*((q-x)⁻¹-(q-t)⁻¹)) := by
  unfold step
  split
  · rw [show t-x = (q-x)-(q-t) by grind only]
    rw [max_rewrite d (q-t) (q-x) (by grind) (by grind)]
  · have e : x = t := by grind
    subst x
    rw [Rat.div_def]
    grind only

def delta (p t x : Nat) (d : Rat) : Rat :=
  if x < t then min d ((p : Rat)-t) * (((p : Rat)-(x+1 : Nat))⁻¹*((p : Rat)-x)⁻¹)
  else ((p : Rat)-t)⁻¹

theorem step_diff (p t x : Nat) (u d : Rat) (ht : t < p) :
    step p t (x+1 : Nat) u d - step p t x u d = delta p t x d := by
  have tp := Rat.natCast_lt_natCast.mpr ht
  have succ : ((x+1 : Nat) : Rat) = (x : Rat) + 1 := Rat.natCast_add _ _
  unfold delta
  split
  · next h =>
    have l := Rat.natCast_le_natCast.mpr (show x+1 ≤ t by omega)
    have r := Rat.natCast_lt_natCast.mpr h
    rw [low _ _ _ _ _ tp l,low _ _ _ _ _ tp (Rat.le_of_lt r)]
    have a : (p : Rat)-(x+1 : Nat) = (p : Rat)-x-1 := by grind only
    rw [a]
    have e := inv_diff ((p : Rat)-x-1) ((p : Rat)-x) (by grind) (by grind)
    rw [show (p : Rat)-x-((p : Rat)-x-1) = 1 by grind only] at e
    have eq : ((p : Rat)-x-1)⁻¹*((p : Rat)-x)⁻¹ =
        ((p : Rat)-x-1)⁻¹-((p : Rat)-x)⁻¹ := by grind only
    rw [eq]
    grind only
  · next h =>
    have l := Rat.natCast_le_natCast.mpr (show t ≤ x by omega)
    unfold step
    rw [if_neg (by grind),if_neg (by grind), Rat.div_def, Rat.div_def]
    grind only


theorem low_pos {p t x : Nat} (ht : t < p) (h : x < t) (d : Rat) (hd : 0 ≤ d) :
    0 ≤ delta p t x d ∧ delta p t x d ≤ ((p : Rat)-t)⁻¹ := by
  have tp := Rat.natCast_lt_natCast.mpr ht
  have h1 := Rat.natCast_le_natCast.mpr (show t+1 ≤ p by omega)
  have h2 := Rat.natCast_le_natCast.mpr (show x+1 ≤ t by omega)
  have h3 := Rat.natCast_lt_natCast.mpr h
  have one : (1 : Rat) ≤ (p : Rat)-t := by
    rw [Rat.natCast_add] at h1
    change (t : Rat) + 1 ≤ (p : Rat) at h1
    grind only
  have pos : (0 : Rat) < (p : Rat)-t := by grind
  have a := inv_anti pos (show (p : Rat)-t ≤ (p : Rat)-(x+1 : Nat) by grind)
  have b := inv_anti pos (show (p : Rat)-t ≤ (p : Rat)-x by grind)
  have pa := Rat.le_of_lt (Rat.inv_pos.mpr (show (0 : Rat) < (p : Rat)-(x+1 : Nat) by grind))
  have pb := Rat.le_of_lt (Rat.inv_pos.mpr (show (0 : Rat) < (p : Rat)-x by grind))
  have lo : 0 ≤ min d ((p : Rat)-t) := by rw [Rat.min_def];split <;> grind
  have hi : min d ((p : Rat)-t) ≤ (p : Rat)-t := by rw [Rat.min_def];split <;> grind
  unfold delta
  rw [if_pos h]
  refine ⟨Rat.mul_nonneg lo (Rat.mul_nonneg pa pb),?_⟩
  have e := Rat.mul_inv_cancel ((p : Rat)-t) (by grind)
  have bd := product lo (Rat.mul_nonneg pa pb) hi (product pa pb a b)
  have id : ((p : Rat)-t)*(((p : Rat)-t)⁻¹*((p : Rat)-t)⁻¹) = ((p : Rat)-t)⁻¹ := by
    rw [← Rat.mul_assoc,e,Rat.one_mul]
  rwa [id] at bd

theorem delta_pos {p t : Nat} (ht : t < p) (x : Nat) {d : Rat} (hd : 0 ≤ d) :
    0 ≤ delta p t x d := by
  by_cases h : x < t
  · exact (low_pos ht h d hd).1
  unfold delta
  rw [if_neg h]
  have := Rat.natCast_lt_natCast.mpr ht
  exact Rat.le_of_lt (Rat.inv_pos.mpr (by grind))

theorem delta_mono {p t x y : Nat} (ht : t < p) (xy : x ≤ y)
    {d e : Rat} (hd : 0 ≤ d) (de : d ≤ e) :
    delta p t x d ≤ delta p t y e := by
  by_cases yy : y < t
  · have xx : x < t := by omega
    have t1 := Rat.natCast_lt_natCast.mpr ht
    have t2 := Rat.natCast_le_natCast.mpr (show y+1 ≤ t by omega)
    have t3 := Rat.natCast_lt_natCast.mpr yy
    have t4 := Rat.natCast_le_natCast.mpr xy
    have t5 := Rat.natCast_le_natCast.mpr (show x+1 ≤ y+1 by omega)
    have hx : (0 : Rat) < (p : Rat)-(x+1 : Nat) := by grind
    have ha : (0 : Rat) < (p : Rat)-x := by grind
    have pos : 0 ≤ min d ((p : Rat)-t) := by rw [Rat.min_def];split <;> grind
    have le : min d ((p : Rat)-t) ≤ min e ((p : Rat)-t) := by
      rw [Rat.min_def,Rat.min_def];split <;> split <;> grind
    have a := Rat.le_of_lt (Rat.inv_pos.mpr hx)
    have b := Rat.le_of_lt (Rat.inv_pos.mpr ha)
    unfold delta
    rw [if_pos xx,if_pos yy]
    exact product pos (Rat.mul_nonneg a b) le
      (product a b (inv_anti (by grind) (by grind)) (inv_anti (by grind) (by grind)))
  have hy : delta p t y e = ((p : Rat)-t)⁻¹ := by unfold delta; rw [if_neg yy]
  rw [hy]
  by_cases xx : x < t
  · exact (low_pos ht xx d hd).2
  unfold delta
  rw [if_neg xx]
  exact Rat.le_refl

theorem step_mono_x {p t x y : Nat} (ht : t < p) (xy : x ≤ y) (u : Rat)
    {d : Rat} (hd : 0 ≤ d) : step p t x u d ≤ step p t y u d := by
  induction y with
  | zero =>
    have e : x = 0 := by omega
    subst x
    exact Rat.le_refl
  | succ y ih =>
    by_cases h : x = y+1
    · subst x; exact Rat.le_refl
    exact Rat.le_trans (ih (by omega)) ((Rat.le_iff_sub_nonneg _ _).mpr
      (by rw [step_diff p t y u d ht]; exact delta_pos ht y hd))

theorem inc_x {p t x y : Nat} (ht : t < p) (xy : x ≤ y) (k : Nat)
    (u v : Rat) {d e : Rat} (hd : 0 ≤ d) (de : d ≤ e) :
    step p t (x+k : Nat) u d - step p t x u d ≤
      step p t (y+k : Nat) v e - step p t y v e := by
  induction k with
  | zero => simp only [Nat.add_zero]; grind only
  | succ k ih =>
    have a := step_diff p t (x+k) u d ht
    have b := step_diff p t (y+k) v e ht
    have c := delta_mono ht (Nat.add_le_add_right xy k) hd de
    rw [← Nat.add_assoc,← Nat.add_assoc y]
    grind only

end OddCover.Slope
