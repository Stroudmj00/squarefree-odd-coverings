import Audit.Hinge

/-! A path raising each active label once per round attains precisely the
diagonal prices at its round endpoints. -/
namespace OddCover.Compare
open OddCover.Path OddCover.Recursion

def origin : Counts := fun _ => 0

def rounds (js : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => rounds js n ++ js

def endpoint (js : List Nat) (a : Nat) := run origin (rounds js a)

theorem run_append (x : Counts) (u v : List Nat) :
    run x (u ++ v) = run (run x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons i is ih => exact ih (bump x i)

theorem one_round (x : Counts) (js : List Nat) (nd : js.Nodup) (i : Nat) :
    run x js i = x i + (if i ∈ js then 1 else 0) := by
  induction js generalizing x with
  | nil => simp [run]
  | cons j js ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [run,ih _ rest]
    by_cases eq : i = j
    · subst i; simp [bump,fresh]
    simp [bump,eq]

theorem value {js : List Nat} (nd : js.Nodup) (a i : Nat) :
    endpoint js a i = if i ∈ js then a else 0 := by
  induction a with
  | zero => simp [endpoint,rounds,origin,run]
  | succ a ih =>
    unfold endpoint at *
    rw [rounds,run_append,one_round _ js nd,ih]
    split <;> omega

theorem moves_in (js : List Nat) (n : Nat) : ∀ i ∈ rounds js n, i ∈ js := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    intro i h
    rcases List.mem_append.mp h with mem|mem
    · exact ih i mem
    exact mem

theorem rounds_add (js : List Nat) (a b : Nat) :
    rounds js (a+b) = rounds js a ++ rounds js b := by
  induction b with
  | zero => simp [rounds]
  | succ b ih => rw [Nat.add_succ,rounds,ih,rounds,List.append_assoc]

theorem grow (x : Counts) (ms : List Nat) : Below x (run x ms) := by
  induction ms generalizing x with
  | nil => exact fun _ => Nat.le_refl _
  | cons i is ih =>
    intro j
    exact Nat.le_trans (show x j ≤ bump x i j by unfold bump;split <;> omega) (ih _ j)

theorem stopped (F : Counts → Rat) (x t : Counts) (h : Below t x) (ms : List Nat) :
    charge F t x ms = 0 := by
  induction ms generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [charge,if_neg (Nat.not_lt_of_le (h i)),ih]
    · grind only
    intro j
    have := h j
    unfold bump
    split <;> omega

theorem prefix_total (F : Counts → Rat) (x : Counts) (us vs : List Nat) :
    F x + charge F (run x us) x (us ++ vs) = F (run x us) := by
  induction us generalizing x with
  | nil =>
    rw [run,List.nil_append,stopped F x x (fun _ => Nat.le_refl _)]
    grind only
  | cons i is ih =>
    have h := grow (bump x i) is i
    have lt : x i < run (bump x i) is i := by simpa [bump,Nat.lt_iff_add_one_le] using h
    rw [List.cons_append,run,charge,if_pos lt]
    have a := ih (bump x i)
    unfold Inc
    grind only

theorem priced_endpoint (F : Counts → Rat) (js : List Nat) (a n : Nat) (h : a ≤ n) :
    F origin + charge F (endpoint js a) origin (rounds js n) = F (endpoint js a) := by
  rw [← Nat.add_sub_of_le h,rounds_add]
  exact prefix_total F _ _ _

theorem benchmark (F : Counts → Rat) (js L : List Nat) (n : Nat) (h : ∀ a ∈ L, a ≤ n) :
    (L.length : Rat) * F origin + paid F (L.map (endpoint js)) origin (rounds js n) =
      (L.map (fun a => F (endpoint js a))).sum := by
  induction L with
  | nil =>
    change (0 : Rat) * _ + 0 = 0
    grind only
  | cons a L ih =>
    have e := priced_endpoint F js a n (h a List.mem_cons_self)
    have rest := ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))
    unfold paid at *
    rw [List.length_cons,Rat.natCast_add,List.map_cons,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    change ((L.length : Rat) + 1) * _ + _ = _
    grind only
end OddCover.Compare
