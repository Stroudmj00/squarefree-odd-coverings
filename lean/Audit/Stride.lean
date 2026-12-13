import Audit.Statement

/-! Restriction to any progression b + q*t with positive stride q. -/
namespace OddCover.Stride
variable (q : Nat)

def part (m : Nat) := Nat.gcd m q
def high (m : Nat) := m / part q m

theorem factor (m : Nat) : high q m * part q m = m :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left m q)

theorem part_dvd (m : Nat) : part q m ∣ q := Nat.gcd_dvd_right m q

theorem high_dvd (m : Nat) : high q m ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m q)

theorem high_gt {m : Nat} (outside : ¬ m ∣ q) (hm : 1 < m) : 1 < high q m := by
  have hp := Nat.pos_of_dvd_of_pos (high_dvd q m) (by omega)
  by_cases h : high q m = 1
  · have e := factor q m
    rw [h, Nat.one_mul] at e
    exact False.elim (outside (e ▸ part_dvd q m))
  · omega

theorem high_coprime [NeZero q] {m : Nat} (sf : Squarefree m) :
    (high q m).Coprime q := by
  have small : (high q m).Coprime (part q m) := by
    let d := Nat.gcd (high q m) (part q m)
    have hd : d*d ∣ m := by
      have z := Nat.mul_dvd_mul (Nat.gcd_dvd_left (high q m) (part q m))
        (Nat.gcd_dvd_right (high q m) (part q m))
      rw [factor q] at z
      exact z
    have hp : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_neZero q))
    have bound : ¬2 ≤ d := fun h => sf d h hd
    exact Nat.coprime_iff_gcd_eq_one.mpr (show d = 1 by omega)
  have rest : (high q m).Coprime (q / part q m) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_neZero q))
  have h := rest.mul_right small
  rwa [Nat.div_mul_cancel (part_dvd q m)] at h

theorem high_odd {m : Nat} (h : m % 2 = 1) : high q m % 2 = 1 := by
  by_cases zero : high q m % 2 = 0
  · have hd := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero zero) (high_dvd q m)
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  · omega

def Ready (b : Int) (r : Row) : Prop :=
  (¬ r.modulus ∣ q) ∧ ∃ t : Int, Hits (b + (q : Int)*t) r

noncomputable def active (C : List Row) (b : Int) : List Row := by
  classical
  exact C.filter fun r => decide (Ready q b r)

theorem mem_active {C : List Row} {b : Int} {r : Row} :
    r ∈ active q C b ↔ r ∈ C ∧ Ready q b r := by
  classical
  simp [active]

noncomputable def seed (b : Int) (r : Row) : Int := by
  classical
  exact if h : Ready q b r then Classical.choose h.2 else 0

theorem seed_hit {b : Int} {r : Row} (ok : Ready q b r) :
    Hits (b + (q : Int) * seed q b r) r := by
  classical
  unfold seed
  rw [dif_pos ok]
  exact Classical.choose_spec ok.2

noncomputable def restrictRow (b : Int) (r : Row) : Row :=
  ⟨high q r.modulus, (seed q b r % (high q r.modulus : Int)).toNat⟩

noncomputable def restrictTo (C : List Row) (b : Int) : List Row :=
  (active q C b).map (restrictRow q b)

theorem project_hit [NeZero q] {b t : Int} {r : Row} (hm : 1 < r.modulus)
    (sf : Squarefree r.modulus) (rd : Ready q b r) (hit : Hits (b + (q : Int)*t) r) :
    Hits t (restrictRow q b r) := by
  let d := high q r.modulus
  have hpos : 1 < d := high_gt q rd.1 hm
  have h0 := seed_hit q rd
  have diff : (r.modulus : Int) ∣ (q : Int) * (t - seed q b r) := by
    have dv := Int.dvd_sub hit h0
    rw [show b + (q : Int)*t - (r.residue : Int) - (b + (q : Int)*seed q b r - (r.residue : Int)) =
      (q : Int) * (t - seed q b r) by rw [Int.mul_sub]; omega] at dv
    exact dv
  have h1 : (d : Int) ∣ (q : Int) * (t - seed q b r) :=
    Int.dvd_trans (Int.natCast_dvd_natCast.mpr (high_dvd q _)) diff
  have h2 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h1)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
  have h3 : d ∣ (t - seed q b r).natAbs := (high_coprime q sf).dvd_of_dvd_mul_left h2
  have h4 : (d : Int) ∣ t - seed q b r :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h3)
  have pos : (d : Int) ≠ 0 := by omega
  change (d : Int) ∣ t - ((seed q b r % (d : Int)).toNat : Int)
  apply Int.dvd_of_emod_eq_zero
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos), Int.emod_emod]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h4)


def TailRows (k : Nat) (R : List Row) : Prop :=
  ∀ r ∈ R, 1 < r.modulus ∧ r.modulus % 2 = 1 ∧ Squarefree r.modulus ∧
    r.modulus.Coprime k

theorem restrict_tail [NeZero q] {k : Nat} {R : List Row}
    (rows : TailRows k R) (b : Int) :
    TailRows (k*q) (restrictTo q R b) := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  obtain ⟨mem,rd⟩ := (mem_active q).mp hr
  obtain ⟨gt,od,sf,cp⟩ := rows _ mem
  exact ⟨high_gt q rd.1 gt, high_odd q od, fun d hd h =>
    sf d hd (Nat.dvd_trans h (high_dvd q _)),
    (Nat.Coprime.coprime_dvd_left (high_dvd q _) cp).mul_right (high_coprime q sf)⟩

theorem restrict_cover [NeZero q] {k : Nat} {R : List Row} {b : Int}
    (rows : TailRows k R) (hits : ∀ t : Int, ∃ r ∈ R, ¬ r.modulus ∣ q ∧
      Hits (b + (q : Int)*t) r) :
    Covers (restrictTo q R b) := by
  intro t
  obtain ⟨r,mem,outside,hit⟩ := hits t
  have rd : Ready q b r := ⟨outside, t, hit⟩
  have hr := rows _ mem
  exact ⟨restrictRow q b r, List.mem_map.mpr ⟨r, (mem_active q).mpr ⟨mem, rd⟩, rfl⟩,
    project_hit q hr.1 hr.2.2.1 rd hit⟩
end OddCover.Stride
