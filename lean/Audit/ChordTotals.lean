import Audit.Chords

/-! The sum of chord slopes over the labels is determined by the
diagonal alone. All rounding in this comparison is outwards. -/
namespace OddCover.Cuts
open OddCover.Fees OddCover.Intervals
set_option maxHeartbeats 850000

theorem total_sub (f g : Nat → Rat) (H : Nat) :
    sumTo (fun i => f i-g i) H = sumTo f H-sumTo g H := by
  induction H with
  | zero => simp only [sumTo];grind only
  | succ i ih => rw [sumTo,sumTo,sumTo,ih];grind only

theorem total_smul (f : Nat → Rat) (a : Rat) (H : Nat) :
    sumTo (fun i => a*f i) H = a*sumTo f H := by
  induction H with
  | zero => simp only [sumTo];grind only
  | succ i ih => rw [sumTo,sumTo,ih];grind only

theorem total_mul (f : Nat → Rat) (a : Rat) (H : Nat) :
    sumTo (fun i => f i*a) H = sumTo f H*a := by
  induction H with
  | zero => simp only [sumTo];grind only
  | succ i ih => rw [sumTo,sumTo,ih];grind only

theorem total_zero (H : Nat) : sumTo (fun _ => 0) H = 0 := by
  induction H with
  | zero => rfl
  | succ i ih => rw [sumTo,ih];grind only

theorem scale_nonneg : 0 ≤ (scale : Rat) := Rat.intCast_nonneg.mpr (by decide)

def scaledPrice (f : Nat → Nat → Rat) (d h : Nat) := (scale : Rat)*f d h

theorem scaled_convex {f : Nat → Nat → Rat} {d : Nat} (h : ConvexPrice (f d)) :
    ConvexPrice (scaledPrice f d) := by
  unfold scaledPrice
  refine ⟨by rw [h.zero];grind only,by rw [h.base];grind only,
    fun _ _ le => Rat.mul_le_mul_of_nonneg_left (h.mono _ _ le) scale_nonneg,?_⟩
  intro i j le
  have q := Rat.mul_le_mul_of_nonneg_left (h.inc _ _ le) scale_nonneg
  grind only

variable {V : Nat → Rat} {k B H : Nat} {f : Nat → Nat → Rat}

theorem scaled_total (fee : Prices V k B H f) (x : Nat) (hx : 1 ≤ x) :
    sumTo (fun d => scaledPrice f d x) H = (scale : Rat)*(V x-V 1) := by
  unfold scaledPrice
  rw [total_smul,fee.total _ hx]

theorem slope_total (fee : Prices V k B H f) {x y : Nat} (hx : 1 ≤ x) (le : x < y) :
    sumTo (fun d => slope (scaledPrice f d) x y) H * span x y =
      (scale : Rat)*V y - (scale : Rat)*V x := by
  rw [← total_mul]
  simp only [slope_mul _ le]
  rw [total_sub,scaled_total fee y (by omega),scaled_total fee x hx]
  grind only

theorem div_order {a b c : Rat} (ab : a ≤ b) (hc : 0 < c) : a/c ≤ b/c := by
  have h := Rat.mul_le_mul_of_nonneg_right ab (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  rwa [Rat.div_def,Rat.div_def]

theorem rounded_slopes (fee : Prices V k B H f) {a b : Node} (ha : a.Valid V)
    (hb : b.Valid V) (hx : 1 ≤ a.x) (lt : a.x < b.x) :
    let total := sumTo (fun d => slope (scaledPrice f d) a.x b.x) H
    (slopeLo a b : Rat) ≤ total ∧ total ≤ (slopeHi a b : Rat) := by
  let w : Int := ((b.x-a.x : Nat) : Int)
  let v := (scale : Rat)*V b.x-(scale : Rat)*V a.x
  have wp : 0 < w := by unfold w;omega
  have pos := Rat.intCast_pos.mpr wp
  have eq : sumTo (fun d => slope (scaledPrice f d) a.x b.x) H = v / (w : Rat) := by
    have cast : (w : Rat) = span a.x b.x := Rat.intCast_natCast _
    rw [cast,← show sumTo (fun d => slope (scaledPrice f d) a.x b.x) H * span a.x b.x = v
      from slope_total fee hx lt,Rat.mul_div_cancel (Rat.ne_of_gt (span_pos lt))]
  dsimp only
  rw [eq]
  have lo : ((b.lo-a.hi : Int) : Rat) ≤ v := by
    rw [Rat.intCast_sub]
    have l := hb.1
    have r := ha.2
    unfold v
    grind only
  have hi : v ≤ ((b.hi-a.lo : Int) : Rat) := by
    rw [Rat.intCast_sub]
    have l := ha.1
    have r := hb.2
    unfold v
    grind only
  exact ⟨Rat.le_trans (floor_le _ _ wp) (div_order lo pos),
    Rat.le_trans (div_order hi pos) (le_ceil _ _ wp)⟩

end OddCover.Cuts
