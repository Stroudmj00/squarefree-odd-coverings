import Audit.Finite
import Audit.Path

/-! Hinge comparison along a common path. Each coordinate keeps its
last price. An increase in price multiplies a nonnegative remaining
hinge gap, so charging the common path preserves the comparison. -/
namespace OddCover.Compare
open OddCover.Path OddCover.Recursion
set_option maxHeartbeats 700000

def hinge (T : List Counts) (i a : Nat) := (T.map (fun t => t i - a)).sum

def gap (T Y : List Counts) (i a : Nat) : Rat :=
  (hinge Y i a : Rat) - hinge T i a

def potential (labels : List Nat) (T Y : List Counts) (x : Counts) (s : Nat → Rat) :=
  (labels.map fun i => s i * gap T Y i (x i)).sum

def paid (F : Counts → Rat) (T : List Counts) (x : Counts) (moves : List Nat) :=
  (T.map (fun t => charge F t x moves)).sum

theorem hinge_zero {T : List Counts} {i a : Nat} (h : ∀ t ∈ T, t i ≤ a) :
    hinge T i a = 0 := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have rest := ih (fun _ mem => h _ (List.mem_cons_of_mem _ mem))
    unfold hinge at *
    rw [List.map_cons,List.sum_cons,Nat.sub_eq_zero_of_le ht,rest]

theorem paid_nil (F : Counts → Rat) (T : List Counts) (x : Counts) : paid F T x [] = 0 := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    unfold paid at *
    rw [List.map_cons,List.sum_cons,charge,ih]
    grind only

theorem paid_move (F : Counts → Rat) (T : List Counts) (x : Counts) (i : Nat) (ms : List Nat) :
    paid F T x (i::ms) = Inc F x i * ((hinge T i (x i) : Rat) - hinge T i (x i+1)) +
      paid F T (bump x i) ms := by
  induction T with
  | nil =>
    change (0 : Rat) = _ * ((0 : Nat) - ((0 : Nat) : Rat)) + 0
    grind only
  | cons t ts ih =>
    have a : ((t i - x i : Nat) : Rat) =
        ((t i - (x i + 1) : Nat) : Rat) + (if x i < t i then 1 else 0) := by
      split
      · rw [show t i - x i = t i - (x i + 1) + 1 by omega,Rat.natCast_add]
        rfl
      · rw [show t i - x i = t i - (x i + 1) by omega]
        grind only
    unfold paid hinge at *
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add]
    rw [ih,a,charge]
    split <;> grind only

theorem replace_sum {js : List Nat} (nd : js.Nodup) {i : Nat} (mem : i ∈ js)
    (f g : Nat → Rat) (other : ∀ j, j ≠ i → f j = g j) :
    (js.map g).sum = (js.map f).sum - f i + g i := by
  induction js with
  | nil => simp at mem
  | cons j js ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    by_cases eq : j = i
    · subst j
      have e := List.map_congr_left (l := js) (f := f) (g := g)
        (fun k hk => other k (fun h => fresh (h ▸ hk)))
      rw [e]
      grind only
    have h := ih rest ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
    rw [h,other j eq]
    grind only

def renew (s : Nat → Rat) (i : Nat) (v : Rat) := fun j => if j = i then v else s j

theorem potential_step (T Y : List Counts) (x : Counts) (s : Nat → Rat)
    {js : List Nat} (nd : js.Nodup) {i : Nat} (mem : i ∈ js) (v : Rat) :
    potential js T Y (bump x i) (renew s i v) =
      potential js T Y x s - s i * gap T Y i (x i) + v * gap T Y i (x i+1) := by
  unfold potential
  have h := replace_sum nd mem (fun j => s j * gap T Y j (x j))
    (fun j => renew s i v j * gap T Y j (bump x i j))
    (fun j ne => by simp [renew,bump,ne])
  simpa only [show renew s i v i = v by simp [renew],
    show bump x i i = x i + 1 by simp [bump]] using h

theorem potential_final (T Y : List Counts) (x : Counts) (s : Nat → Rat)
    (js : List Nat) (finish : ∀ i ∈ js, (∀ t ∈ T, t i ≤ x i) ∧ ∀ y ∈ Y, y i ≤ x i) :
    potential js T Y x s = 0 := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    have a := finish i List.mem_cons_self
    have b := ih (fun _ h => finish _ (List.mem_cons_of_mem _ h))
    have z : gap T Y i (x i) = 0 := by
      rw [gap,hinge_zero a.1,hinge_zero a.2]
      grind only
    unfold potential at *
    rw [List.map_cons,List.sum_cons,b,z]
    grind only

theorem path_inc {F : Counts → Rat} (hf : Shape F) : Path.IncreasingDifferences F := by
  intro x y xy i
  let d : Counts := fun j => if j = i then 1 else 0
  have eq (z : Counts) : bump z i = fun j => z j + d j := by
    funext j; unfold bump d; split <;> omega
  unfold Inc
  rw [eq,eq]
  exact hf.inc x y d xy


theorem compare_paths {F : Counts → Rat} (hf : Shape F)
    {T Y : List Counts} {js : List Nat} (nd : js.Nodup)
    (major : ∀ i ∈ js, ∀ a, hinge T i a ≤ hinge Y i a)
    (x : Counts) (s : Nat → Rat) (ms : List Nat)
    (start : ∀ i, s i ≤ Inc F x i) (moves : ∀ i ∈ ms, i ∈ js)
    (finish : ∀ i ∈ js, (∀ t ∈ T, t i ≤ run x ms i) ∧ ∀ y ∈ Y, y i ≤ run x ms i) :
    potential js T Y x s ≤ paid F Y x ms - paid F T x ms := by
  induction ms generalizing x s with
  | nil =>
    rw [paid_nil,paid_nil,potential_final T Y x s js finish]
    grind only
  | cons i ms ih =>
    have mem := moves i List.mem_cons_self
    have nxt (j : Nat) : renew s i (Inc F x i) j ≤ Inc F (bump x i) j := by
      have h := path_inc hf x (bump x i) (fun k => by unfold bump; split <;> omega) j
      unfold renew
      split
      · next e => subst j; exact h
      exact Rat.le_trans (start j) h
    have cmp := ih (bump x i) (renew s i (Inc F x i)) nxt
      (fun j hj => moves j (List.mem_cons_of_mem _ hj)) finish
    rw [potential_step T Y x s nd mem] at cmp
    have pos : 0 ≤ gap T Y i (x i) :=
      (Rat.le_iff_sub_nonneg _ _).mp (Rat.natCast_le_natCast.mpr (major i mem (x i)))
    have cost := Rat.mul_le_mul_of_nonneg_right (start i) pos
    have change : Inc F x i * gap T Y i (x i) - Inc F x i * gap T Y i (x i+1) =
        Inc F x i * ((hinge Y i (x i) : Rat) - hinge Y i (x i+1)) -
        Inc F x i * ((hinge T i (x i) : Rat) - hinge T i (x i+1)) := by
      unfold gap
      grind only
    rw [paid_move,paid_move]
    grind only

theorem common_path {F : Counts → Rat} (hf : Shape F)
    {T Y : List Counts} {js : List Nat} (nd : js.Nodup)
    (major : ∀ i ∈ js, ∀ a, hinge T i a ≤ hinge Y i a)
    (ms : List Nat) (moves : ∀ i ∈ ms, i ∈ js)
    (finish : ∀ i ∈ js, (∀ t ∈ T, t i ≤ run (fun _ => 0) ms i) ∧
      ∀ y ∈ Y, y i ≤ run (fun _ => 0) ms i) :
    paid F T (fun _ => 0) ms ≤ paid F Y (fun _ => 0) ms := by
  have inc (i : Nat) : 0 ≤ Inc F (fun _ => 0) i := by
    apply (Rat.le_iff_sub_nonneg _ _).mp
    exact hf.mono _ _ (fun j => Nat.zero_le _)
  have price := compare_paths hf nd major (fun _ => 0) (fun _ => 0) ms inc moves finish
  have zero (l : List Nat) : potential l T Y (fun _ => 0) (fun _ => 0) = 0 := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      unfold potential at *
      rw [List.map_cons,List.sum_cons,ih]
      grind only
  rw [zero] at price
  exact (Rat.le_iff_sub_nonneg _ _).mpr price

#print axioms OddCover.Compare.common_path
end OddCover.Compare
