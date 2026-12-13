import Audit.Coefficients

/-! Executable interval recurrence. The prime list is processed from
right to left. The doubling condition prevents a read of the fallback
entry for any requested point. -/
namespace OddCover.Intervals
open OddCover.Recursion

structure Table where
  high : Triple
  data : List (Nat × Box)
  deriving Repr

def fill (mesh : List Nat) (high : Triple) (f : Nat → Box) : Table :=
  ⟨high,mesh.map (fun x => (x,f x))⟩

def readBox (z : Table) (x : Nat) := (z.data.lookup x).getD (Box.exact 0)

theorem read_fill {mesh : List Nat} {x : Nat} (mem : x ∈ mesh) (high : Triple) (f : Nat → Box) :
    readBox (fill mesh high f) x = f x := by
  have eq : (mesh.map (fun y => (y,f y))).lookup x = some (f x) := by
    induction mesh with
    | nil => simp at mem
    | cons y ys ih =>
      by_cases h : x = y
      · subst y
        simp
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h,ih ((List.mem_cons.mp mem).resolve_left h)]
  unfold readBox fill
  simp [eq]

def nextBox (s : Int) (p t x : Nat) (a b : Box) : Box :=
  ⟨bottom p t x s a.lo b.lo,top p t x s a.hi b.hi⟩

def push (mesh : List Nat) (P : Nat) (s : Int) (p t : Nat) (z : Table) : Table :=
  let new := update z.high s p t
  fill mesh new fun x => if x < P then
    nextBox s p t x (readBox z x) (readBox z (x+x))
    else highBox new P x

def runTable (mesh : List Nat) (j : Nat) (s : Int) (t : Nat → Nat) (ps : List Nat) :=
  let P := 2^j
  ps.reverse.foldl (fun z p => push mesh P s p (t p) z)
    (fill mesh (start s P) (highBox (start s P) P))

def Closed (mesh : List Nat) (P : Nat) := ∀ x ∈ mesh, x < P → x+x ∈ mesh

def Valid (mesh : List Nat) (j : Nat) (s : Int) (t : Nat → Nat) (ps : List Nat) (z : Table) :=
  z.high.valid s (coefficients j t ps) ∧
  ∀ x ∈ mesh, (readBox z x).holds s (diagonal j t ps x)

theorem table_sound (mesh : List Nat) (j : Nat) (s : Int) (t : Nat → Nat) (ps : List Nat)
    (closed : Closed mesh (2^j)) (pos : 0 ≤ s) (safe : ∀ p ∈ ps, t p < p ∧ p ≤ 2^j) :
    Valid mesh j s t ps (runTable mesh j s t ps) := by
  have pp : 0 < 2^j := Nat.pow_pos (by decide)
  induction ps with
  | nil =>
    have init := start_valid s (2^j)
    refine ⟨init,?_⟩
    intro x mem
    unfold runTable
    simp only [List.reverse_nil,List.foldl_nil,read_fill mem]
    have h := high_valid init pp x
    have eq := initial ((2^j : Nat) : Rat) x (Rat.natCast_lt_natCast.mpr pp)
    have val : diagonal j t [] x =
        eval ⟨0,0,3*((2^j : Nat) : Rat)⟩ (↑(2^j : Nat)) x := by
      dsimp only [diagonal,eval]
      grind only
    rw [val]
    exact h
  | cons p ps ih =>
    obtain ⟨v,lower⟩ := ih (fun _ h => safe _ (List.mem_cons_of_mem _ h))
    have ht := (safe p List.mem_cons_self).1
    have next := update_valid v ht
    have eq : runTable mesh j s t (p::ps) =
        push mesh (2^j) s p (t p) (runTable mesh j s t ps) := by
      simp [runTable,List.foldl_reverse]
    rw [eq]
    refine ⟨next,?_⟩
    intro x mem
    unfold push
    dsimp only
    rw [read_fill mem]
    split
    · next small =>
      rw [diagonal]
      exact enclosure ht x pos (lower x mem) (lower _ (closed x mem small))
    · next large =>
      have within (q : Nat) (hq : q ∈ p::ps) := Nat.le_trans
        (Nat.le_of_lt (safe q hq).1) (safe q hq).2
      rw [large_exact j t _ within _ (by omega)]
      exact high_valid next pp x

theorem diagonal_box {k j : Nat} {t : Nat → Nat} {ps mesh : List Nat}
    (S : Schedule k j ps t) (closed : Closed mesh (2^j)) {s : Int} (pos : 0 ≤ s)
    {x : Nat} (mem : x ∈ mesh) :
    (readBox (runTable mesh j s t ps) x).holds s (diagonal j t ps x) :=
  (table_sound mesh j s t ps closed pos
    (fun q h => ⟨S.thresholds q h,S.limit q h⟩)).2 x mem

#print axioms OddCover.Intervals.table_sound
end OddCover.Intervals
