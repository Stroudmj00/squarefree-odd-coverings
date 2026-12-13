import Audit.Intervals

/-! Integer lower and upper endpoints for the three high-range
coefficients. All intervals are in units of 1/s. -/
namespace OddCover.Intervals
set_option maxHeartbeats 800000

structure Box where
  lo : Int
  hi : Int
  deriving Repr

def Box.holds (u : Box) (s : Int) (x : Rat) := Encloses s u.lo u.hi x

def Box.exact (a : Int) : Box := ⟨a,a⟩

def Box.plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩

def Box.times (a : Box) (m : Nat) : Box := ⟨a.lo*m,a.hi*m⟩

def Box.over (a : Box) (h : Int) : Box := ⟨a.lo/h,up a.hi h⟩

def Box.minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩

variable {a b : Box} {s : Int} {x y : Rat}

theorem Box.holds.plus (ha : a.holds s x) (hb : b.holds s y) : (a.plus b).holds s (x+y) := by
  unfold Box.holds Encloses at *
  simp only [Box.plus,Rat.intCast_add]
  rw [show (s : Rat)*(x+y) = s*x+s*y by grind only]
  constructor <;> grind only

theorem Box.holds.minus (ha : a.holds s x) (hb : b.holds s y) : (a.minus b).holds s (x-y) := by
  unfold Box.holds Encloses at *
  simp only [Box.minus,Rat.intCast_sub]
  rw [show (s : Rat)*(x-y) = s*x-s*y by grind only]
  constructor <;> grind only

theorem Box.holds.times (ha : a.holds s x) (m : Nat) : (a.times m).holds s (x*m) := by
  have left := Rat.mul_le_mul_of_nonneg_right ha.1
    (show (0 : Rat) ≤ m from Rat.natCast_nonneg)
  have right := Rat.mul_le_mul_of_nonneg_right ha.2
    (show (0 : Rat) ≤ m from Rat.natCast_nonneg)
  simp only [Box.holds,Encloses,Box.times,Rat.intCast_mul,Rat.intCast_natCast]
  rw [← Rat.mul_assoc]
  exact ⟨left,right⟩

theorem Box.holds.over (ha : a.holds s x) {h : Int} (pos : 0 < h) :
    (a.over h).holds s (x/h) := by
  have p : (0 : Rat) < h := Rat.intCast_lt_intCast.mpr pos
  have ip := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have left := Rat.mul_le_mul_of_nonneg_right ha.1 ip
  have right := Rat.mul_le_mul_of_nonneg_right ha.2 ip
  have l := floor_le a.lo h pos
  have u := le_ceil a.hi h pos
  simp only [Box.holds,Encloses,Box.over,Rat.div_def] at l u ⊢
  rw [← Rat.mul_assoc]
  exact ⟨Rat.le_trans l left,Rat.le_trans right u⟩

theorem unit (s : Int) : (Box.exact s).holds s 1 := by
  simp only [Box.holds,Encloses,Box.exact,Rat.mul_one]
  exact ⟨Rat.le_refl,Rat.le_refl⟩

theorem scaled_nat (s : Int) (m : Nat) : (Box.exact (s*m)).holds s m := by
  simp only [Box.holds,Encloses,Box.exact,Rat.intCast_mul,Rat.intCast_natCast]
  exact ⟨Rat.le_refl,Rat.le_refl⟩

structure Triple where
  A : Box
  B : Box
  C : Box
  deriving Repr

def Triple.valid (z : Triple) (s : Int) (k : Coeff) :=
  z.A.holds s k.a ∧ z.B.holds s k.b ∧ z.C.holds s k.c

def update (z : Triple) (s : Int) (p t : Nat) : Triple :=
  let h := (p : Int)-t
  ⟨z.A.plus ((z.A.plus (Box.exact s)).over h),
   z.B.plus ((Box.exact (s*t)).over h),
   z.C.plus ((z.C.times 7).over h)⟩

theorem update_valid {z : Triple} {k : Coeff} (valid : z.valid s k)
    {p t : Nat} (ht : t < p) : (update z s p t).valid s (advance k p t) := by
  have pos : (0 : Int) < (p : Int)-t := by omega
  obtain ⟨a,b,c⟩ := valid
  have A := a.plus ((a.plus (unit s)).over pos)
  have B := b.plus ((scaled_nat s t).over pos)
  have C := c.plus ((c.times 7).over pos)
  simp only [Rat.intCast_sub,Rat.intCast_natCast,Rat.natCast_ofNat] at A B C
  rw [Rat.mul_comm k.c] at C
  exact ⟨A,B,C⟩

def start (s : Int) (P : Nat) : Triple :=
  ⟨Box.exact 0,Box.exact 0,Box.exact (s*((3*P : Nat) : Int))⟩

theorem start_valid (s : Int) (P : Nat) : (start s P).valid s ⟨0,0,3*(P : Rat)⟩ := by
  have zero := scaled_nat s 0
  change (Box.exact (s*(0:Int))).holds s 0 at zero
  rw [Int.mul_zero] at zero
  have h := scaled_nat s (3*P)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
  exact ⟨zero,zero,h⟩

def highBox (z : Triple) (P x : Nat) :=
  ((z.A.times x).minus z.B).plus ((z.C.times (x^3)).over ((P^3 : Nat) : Int))

theorem cube_div (x y : Rat) (pos : 0 < y) : (x/y)^3 = x^3/y^3 := by
  have nz := Rat.mul_inv_cancel y (by grind)
  have py : 0 < y^3 := by
    have h := Rat.mul_pos (Rat.mul_pos pos pos) pos
    grind only
  have q := Rat.mul_inv_cancel (y^3) (by grind)
  have i : y^3 * (y⁻¹)^3 = 1 := by
    rw [show y^3*(y⁻¹)^3 = (y*y⁻¹)^3 by grind only,nz]
    grind only
  have eq : (y^3)⁻¹ = (y⁻¹)^3 := by
    have h : (y^3)⁻¹*(y^3*(y⁻¹)^3) = (y^3*(y^3)⁻¹)*(y⁻¹)^3 := by grind only
    rw [i,q] at h
    grind only
  rw [Rat.div_def,Rat.div_def,eq]
  grind only

theorem high_valid {z : Triple} {k : Coeff} (valid : z.valid s k) {P : Nat}
    (pos : 0 < P) (x : Nat) : (highBox z P x).holds s (eval k P x) := by
  obtain ⟨a,b,c⟩ := valid
  have pp : (0 : Int) < ((P^3 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.pow_pos pos)
  have h := ((a.times x).minus b).plus ((c.times (x^3)).over pp)
  rw [Rat.intCast_natCast,Rat.natCast_pow,Rat.natCast_pow] at h
  unfold eval
  rw [cube_div _ _ (Rat.natCast_lt_natCast.mpr pos)]
  rw [Rat.div_def,Rat.mul_assoc] at h
  rw [Rat.div_def]
  exact h
end OddCover.Intervals
