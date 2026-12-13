import Audit.Comparison

/-! Independent prices at a suffix cut (II.2). At level a, raise
coordinates 0 through B-1 in order. Prices below one vanish. -/
namespace OddCover.Fees
open OddCover.Recursion OddCover.Path OddCover.Compare
set_option maxHeartbeats 600000

def stage (a i : Nat) : Counts := fun d => if d < i then a+1 else a

def rate (F : Counts → Rat) (d a : Nat) : Rat := Inc F (stage a d) d

def fee (F : Counts → Rat) (d : Nat) : Nat → Rat
  | 0 => 0
  | a+1 => fee F d a + if a = 0 then 0 else rate F d a

def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | i+1 => sumTo f i + f i

def bill (F : Counts → Rat) (n : Counts) (a B : Nat) :=
  sumTo (fun d => fee F d (min (n d) a)) B

variable {F : Counts → Rat}

theorem stage_zero (a : Nat) : stage a 0 = fun _ => a := by
  funext d; simp [stage]

theorem stage_next (a i : Nat) : stage a (i+1) = bump (stage a i) i := by
  funext d
  dsimp only [stage,bump]
  split <;> split <;> split <;> omega

theorem rate_nonneg (hf : Shape F) (d a : Nat) : 0 ≤ rate F d a := by
  apply (Rat.le_iff_sub_nonneg _ _).mp
  apply hf.mono
  intro j
  unfold bump
  split <;> omega

theorem rate_mono (hf : Shape F) (d a b : Nat) (le : a ≤ b) :
    rate F d a ≤ rate F d b := by
  apply path_inc hf
  intro i
  unfold stage
  split <;> omega

theorem fee_base (F : Counts → Rat) (d : Nat) : fee F d 1 = 0 := by
  rw [fee,fee,if_pos rfl]
  grind only

theorem fee_step (F : Counts → Rat) (d a : Nat) :
    fee F d (a+1) - fee F d a = if a = 0 then 0 else rate F d a := by
  rw [fee]
  grind only

theorem fee_convex (hf : Shape F) (d a b : Nat) (le : a ≤ b) :
    fee F d (a+1) - fee F d a ≤ fee F d (b+1) - fee F d b := by
  rw [fee_step,fee_step]
  by_cases z : a = 0
  · rw [if_pos z]
    split
    · exact Rat.le_refl
    exact rate_nonneg hf _ _
  rw [if_neg z,if_neg (show b ≠ 0 by omega)]
  exact rate_mono hf _ _ _ le

theorem fee_mono (hf : Shape F) (d a b : Nat) (le : a ≤ b) :
    fee F d a ≤ fee F d b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Rat.le_refl
  | succ b ih =>
    by_cases z : a = b+1
    · rw [z]; exact Rat.le_refl
    have c := ih (by omega)
    have h := rate_nonneg hf d b
    rw [fee]
    split <;> grind only

theorem fee_clipped (F : Counts → Rat) (d a n : Nat) (ha : 1 ≤ a) :
    fee F d (min n (a+1)) = fee F d (min n a) + if a < n then rate F d a else 0 := by
  by_cases h : a < n
  · rw [if_pos h,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),
      fee,if_neg (by omega)]
  rw [if_neg h,Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
  grind only

theorem clip_compare (hf : Shape F) (n : Counts) (a i : Nat) :
    F (clip (stage a (i+1)) n) ≤ F (clip (stage a i) n) +
      if a < n i then rate F i a else 0 := by
  rw [stage_next,clip_step,show stage a i i = a by simp [stage]]
  have h := path_inc hf (clip (stage a i) n) (stage a i)
    (fun j => Nat.min_le_left _ _) i
  unfold rate Inc at *
  split <;> grind only

theorem partial_bill (hf : Shape F) (n : Counts) (a B : Nat) (ha : 1 ≤ a) :
    F (clip (stage a B) n) + bill F n a B ≤
      F (clip (fun _ => a) n) + bill F n (a+1) B := by
  induction B with
  | zero =>
    rw [stage_zero]
    exact Rat.le_refl
  | succ i ih =>
    have h := clip_compare hf n a i
    unfold bill at *
    rw [sumTo,sumTo,fee_clipped F i a _ ha]
    grind only

theorem level_bound (hf : Shape F) (n : Counts) (B : Nat) (outside : ∀ i, B ≤ i → n i ≤ 1)
    (a : Nat) (ha : 1 ≤ a) :
    F (clip (fun _ => a) n) ≤ F (fun _ => 1) + bill F n a B := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases z : a = 0
    · subst a
      have h := hf.mono (clip (fun _ => 1) n) (fun _ => 1) (fun _ => Nat.min_le_left _ _)
      have empty (k : Nat) : bill F n 1 k = 0 := by
        induction k with
        | zero => rfl
        | succ k ih =>
          unfold bill at *
          rw [sumTo,ih]
          have e : min (n k) 1 = 0 ∨ min (n k) 1 = 1 := by omega
          rcases e with h|h
          · rw [h,fee]; grind only
          rw [h,fee_base]; grind only
      rw [empty]
      grind only
    have eq : clip (stage a B) n = clip (fun _ => a+1) n := by
      funext i
      dsimp only [clip,stage]
      split
      · rfl
      · next h => have := outside i (by omega); omega
    have h := partial_bill hf n a B (by omega)
    rw [eq] at h
    have prev := ih (by omega)
    grind only


theorem bill_upper (hf : Shape F) (n : Counts) (B : Nat)
    (outside : ∀ i, B ≤ i → n i ≤ 1) (a : Nat) (ha : 1 ≤ a) (cap : ∀ i, n i ≤ a) :
    F n ≤ F (fun _ => 1) + sumTo (fun d => fee F d (n d)) B := by
  have eq : clip (fun _ => a) n = n := funext (fun i => Nat.min_eq_right (cap i))
  have eq' : (fun d => fee F d (min (n d) a)) = (fun d => fee F d (n d)) :=
    funext (fun d => by rw [Nat.min_eq_left (cap d)])
  have h := level_bound hf n B outside a ha
  unfold bill at h
  rwa [eq,eq'] at h

theorem level_total (F : Counts → Rat) (B a : Nat) (ha : 1 ≤ a) :
    F (stage a B) + sumTo (fun i => fee F i a) B =
      F (fun _ => a) + sumTo (fun i => fee F i (a+1)) B := by
  induction B with
  | zero => rw [stage_zero]; rfl
  | succ i ih =>
    have h : F (stage a (i+1)) - F (stage a i) = rate F i a := by
      rw [stage_next]; rfl
    have e := fee_step F i a
    rw [if_neg (by omega)] at e
    rw [sumTo,sumTo]
    grind only

theorem fee_total (F : Counts → Rat) (V : Nat → Rat) (B : Nat)
    (all : ∀ a, F (fun _ => a) = V a)
    (endpoints : ∀ a, F (stage a B) = V (a+1)) (h : Nat) (pos : 1 ≤ h) :
    sumTo (fun i => fee F i h) B = V h - V 1 := by
  induction h with
  | zero => omega
  | succ a ih =>
    by_cases z : a = 0
    · subst a
      have emp (k : Nat) : sumTo (fun i => fee F i 1) k = 0 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [sumTo,ih,fee_base]; grind only
      rw [emp]
      grind only
    have h := level_total F B a (by omega)
    rw [endpoints,all] at h
    have q := ih (by omega)
    grind only

#print axioms OddCover.Fees.bill_upper
#print axioms OddCover.Fees.fee_total
end OddCover.Fees
