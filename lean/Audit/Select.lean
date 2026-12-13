import Audit.Statement

/-! Selecting actual digits, avoiding occupied pure residues, and choosing
their names. Duplicate occurrences count even if their residues coincide. -/
namespace OddCover.Low

def rowsAt (C : List Row) (m : Nat) := C.filter (fun r => r.modulus == m)

theorem rows_length (C : List Row) (m : Nat) : (rowsAt C m).length = Uses m C := by
  unfold Uses rowsAt
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  rfl

theorem rows_mem {r : Row} {C : List Row} {m : Nat} :
    r ∈ rowsAt C m ↔ r ∈ C ∧ r.modulus = m := by simp [rowsAt]

theorem unique_count {C : List Row} {p m : Nat} (ok : Allowed p C) (neq : m ≠ p) :
    Uses m C ≤ 1 := by
  unfold Uses
  rw [← List.count_filter (p := fun k => k != p) (a := m) (by simp [neq])]
  have h := ok.2
  generalize (C.map Row.modulus).filter (fun k => k != p) = xs at *
  induction xs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp h
    by_cases hm : a = m
    · subst a
      rw [List.count_cons, List.count_eq_zero_of_not_mem absent]
      simp
    · simpa [List.count_cons, hm] using ih rest

def code (C : List Row) (m : Nat) : Nat :=
  ((rowsAt C m).headD ⟨m,0⟩).residue

theorem determined {p : Nat} {C : List Row} (ok : Allowed p C) {r : Row}
    (mem : r ∈ C) {m : Nat} (eq : r.modulus = m) (neq : m ≠ p) :
    r.residue = code C m := by
  have count := unique_count ok neq
  rw [← rows_length] at count
  have hr := rows_mem.mpr (And.intro mem eq)
  unfold code
  generalize rowsAt C m = xs at *
  cases xs with
  | nil => simp at hr
  | cons z zs =>
    cases zs with
    | nil => simp at hr; subst r; rfl
    | cons y ys => simp at count

theorem digit_of_hit {n : Int} {r : Row} {q : Nat} (hit : Hits n r)
    (dv : q ∣ r.modulus) : n % (q : Int) = ((r.residue % q : Nat) : Int) := by
  rw [Int.natCast_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.natCast_dvd_natCast.mpr dv) hit)

theorem spare {α : Type} [DecidableEq α] (xs blocked : List α) (distinct : xs.Nodup) :
    ∃ ys : List α, ys.Nodup ∧ xs.length ≤ ys.length + blocked.length ∧
       ∀ y ∈ ys, y ∈ xs ∧ y ∉ blocked := by
  induction blocked generalizing xs with
  | nil => exact ⟨xs, distinct, by simp, fun y hy => ⟨hy, by simp⟩⟩
  | cons b bs ih =>
    obtain ⟨ys, nd, len, good⟩ := ih (xs.erase b) (distinct.erase b)
    refine ⟨ys, nd, ?_, ?_⟩
    · rw [List.length_erase] at len
      rw [List.length_cons]
      split at len <;> omega
    · intro y hy
      obtain ⟨mem, free⟩ := good y hy
      refine ⟨List.mem_of_mem_erase mem, ?_⟩
      intro h
      rcases List.mem_cons.mp h with e|bad
      · subst y; exact distinct.not_mem_erase mem
      · exact free bad

structure Picks (C : List Row) (q k : Nat) (f : Nat → Nat) : Prop where
  lt : ∀ i, i < k → f i < q
  inj : ∀ i j, i < k → j < k → f i = f j → i = j
  free : ∀ i, i < k → ∀ r ∈ C, r.modulus = q → f i ≠ r.residue % q

theorem select (C : List Row) (q k : Nat) (enough : Uses q C + k ≤ q) :
    ∃ f, Picks C q k f := by
  obtain ⟨ys, nd, len, good⟩ := spare (List.range q)
    ((rowsAt C q).map (fun r => r.residue % q)) List.nodup_range
  rw [List.length_range, List.length_map, rows_length] at len
  have size : k ≤ ys.length := by omega
  let f := fun i => ys.getD i 0
  have val (i : Nat) (h : i < k) : f i = ys[i]'(by omega) := by
    simp [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ys.length by omega)]
  have inside (i : Nat) (h : i < k) : f i ∈ ys := by rw [val i h]; exact List.getElem_mem _
  refine ⟨f, fun i h => List.mem_range.mp (good _ (inside i h)).1, ?_, ?_⟩
  · intro i j hi hj eq
    rw [val i hi, val j hj] at eq
    have step := List.pairwise_iff_getElem.mp nd
    by_cases ij : i < j
    · exact False.elim ((step i j (by omega) (by omega) ij) eq)
    by_cases ji : j < i
    · exact False.elim ((step j i (by omega) (by omega) ji) eq.symm)
    omega
  · intro i h r mem eq same
    exact (good _ (inside i h)).2 (List.mem_map.mpr ⟨r, rows_mem.mpr ⟨mem, eq⟩, same.symm⟩)

def swapAt (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

theorem prefer {C : List Row} {q k : Nat} {f : Nat → Nat} (sel : Picks C q k f)
    (b : Nat) (hb : b < k) (target : Nat) :
    ∃ g, Picks C q k g ∧ (∀ i, i < b → g i = f i) ∧
      (∀ i, i < k → ∃ j, j < k ∧ g i = f j) ∧
      ∀ i, i < k → g i = target → i ≤ b := by
  by_cases ex : ∃ j, b < j ∧ j < k ∧ f j = target
  · obtain ⟨j, bj, jk, hj⟩ := ex
    let s := swapAt b j
    have bound (i : Nat) (hi : i < k) : s i < k := by
      unfold s swapAt; split <;> (first | omega | split <;> omega)
    have twice (i : Nat) : s (s i) = i := by
      unfold s swapAt
      grind
    refine ⟨fun i => f (s i), ?_, ?_, fun i hi => ⟨s i, bound i hi, rfl⟩, ?_⟩
    · refine ⟨fun i hi => sel.lt _ (bound i hi), ?_, fun i hi => sel.free _ (bound i hi)⟩
      intro i l hi hl h
      have := congrArg s (sel.inj _ _ (bound i hi) (bound l hl) h)
      simpa only [twice] using this
    · intro i hi
      have sh : s i = i := by unfold s swapAt; grind
      exact congrArg f sh
    · intro i hi h
      have z := sel.inj _ _ (bound i hi) jk (h.trans hj.symm)
      have sji : s j = b := by simp [s, swapAt, Nat.ne_of_gt bj]
      have := congrArg s z
      rw [twice, sji] at this
      omega
  · exact ⟨f, sel, fun _ _ => rfl, fun i hi => ⟨i, hi, rfl⟩, fun i hi h => Nat.le_of_not_gt
      (fun gt => ex ⟨i, gt, hi, h⟩)⟩

theorem locate {C : List Row} {q k : Nat} {f : Nat → Nat} (sel : Picks C q k f)
    (value t : Nat) (pos : 0 < t) (limit : ∀ i, i < k → f i = value → i < t) :
    ∃ j, j < t ∧ ∀ i, i < k → f i = value → i = j := by
  by_cases h : ∃ i, i < k ∧ f i = value
  · obtain ⟨i, hi, hit⟩ := h
    exact ⟨i, limit i hi hit, fun j hj he => sel.inj j i hj hi (he.trans hit.symm)⟩
  · exact ⟨0, pos, fun i hi he => False.elim (h ⟨i, hi, he⟩)⟩

theorem prefer_two {C : List Row} {q k : Nat} {f : Nat → Nat} (sel : Picks C q k f)
    (hk : 1 < k) (x y : Nat) :
    ∃ g, Picks C q k g ∧ (∀ i, i < k → g i = x → i = 0) ∧
      ∀ i, i < k → g i = y → i < 2 := by
  obtain ⟨h, sh, _, _, first⟩ := prefer sel 0 (by omega) x
  obtain ⟨g, sg, preserve, same, second⟩ := prefer sh 1 hk y
  refine ⟨g, sg, ?_, fun i hi e => Nat.lt_succ_of_le (second i hi e)⟩
  intro i hi e
  obtain ⟨j, hj, ij⟩ := same i hi
  have zero : j = 0 := Nat.eq_zero_of_le_zero (first j hj (ij.symm.trans e))
  subst j
  exact sg.inj i 0 hi (by omega) (ij.trans (preserve 0 (by decide)).symm)

end OddCover.Low
