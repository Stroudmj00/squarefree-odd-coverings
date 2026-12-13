import Std

/-! The 128-to-four containment step of II.2. The witness table is data.
The kernel checks every relabeling and every surviving cell. -/
namespace OddCover.Grid
set_option maxRecDepth 3500
set_option maxHeartbeats 900000
set_option Elab.async false

structure Cell where
  i : Nat
  j : Nat
  k : Nat
  deriving DecidableEq, Repr

structure Layout where
  a : Nat
  b : Nat
  c : Nat
  u : Nat
  v : Nat
  w : Nat
  deriving DecidableEq, Repr

def box : List Cell :=
  (List.range 2).flatMap fun i => (List.range 4).flatMap fun j =>
    (List.range 2).map fun k => ⟨i,j,k⟩

def normalized : List Layout :=
  (List.range 2).flatMap fun a => (List.range 2).flatMap fun b =>
  (List.range 2).flatMap fun c => (List.range 2).flatMap fun u =>
  (List.range 4).flatMap fun v => (List.range 2).map fun w => ⟨a,b,c,u,v,w⟩

def survives (s : Layout) (x : Cell) : Bool :=
  !((x.i == 0 && x.j == 0) || (x.i == s.a && x.k == 0) ||
    (x.j == s.b && x.k == s.c) || (x.i == s.u && x.j == s.v && x.k == s.w))

def cells (s : Layout) := box.filter (survives s)

def representatives : List Layout :=
  [⟨1, 1, 1, 0, 1, 0⟩,
   ⟨1, 1, 1, 0, 2, 0⟩,
   ⟨1, 1, 1, 0, 2, 1⟩,
   ⟨0, 1, 1, 0, 2, 1⟩]

structure Witness where
  source : Layout
  swap : Bool
  flipI : Bool
  flipK : Bool
  perm : List Nat

def image (r : Witness) (x : Cell) : Cell :=
  let i := if r.swap then x.k else x.i
  let k := if r.swap then x.i else x.k
  ⟨if r.flipI then 1-i else i, r.perm.getD x.j 4, if r.flipK then 1-k else k⟩

private def table : List Witness := [
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 2, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 3, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, true, false, true, [0, 1, 3, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, true, false, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, true, false, [1, 0, 3, 2]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, true, false, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨0, 1, 1, 0, 2, 1⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨0, 1, 1, 0, 2, 1⟩, false, false, false, [0, 1, 3, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, false, true, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, true, false, true, [1, 2, 0, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, true, false, true, [1, 2, 0, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, true, false, true, [1, 3, 0, 2]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, true, false, true, [1, 3, 0, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 2, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 2, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 3, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 3, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 2, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 3, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, true, true, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, true, true, [2, 0, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, true, true, [3, 0, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨0, 1, 1, 0, 2, 1⟩, true, true, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, false, false, [0, 2, 1, 3]⟩,
  ⟨⟨0, 1, 1, 0, 2, 1⟩, true, true, false, [1, 0, 3, 2]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, false, false, [0, 3, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, false, false, [0, 2, 1, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, false, false, [0, 3, 1, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 1⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, false, false, false, [0, 1, 3, 2]⟩,
  ⟨⟨1, 1, 1, 0, 2, 1⟩, false, false, false, [0, 1, 3, 2]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, true, true, true, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, true, true, true, [1, 0, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, false, false, [0, 1, 2, 3]⟩,
  ⟨⟨1, 1, 1, 0, 2, 0⟩, true, true, true, [1, 0, 3, 2]⟩]

private def entry (s : Layout) : Witness :=
  let j := 64*s.a + 32*s.b + 16*s.c + 8*s.u + 2*s.v + s.w
  table.getD j ⟨s,false,false,false,[]⟩

private def check (s : Layout) : Bool :=
  let r := entry s
  decide (r.source ∈ representatives ∧ r.perm.Perm [0,1,2,3] ∧
    ((cells r.source).map (image r)).Nodup) &&
  (cells r.source).all (fun x => decide (image r x ∈ cells s))

theorem counts : normalized.length = 128 ∧ normalized.Nodup ∧
    representatives.map (fun s => (cells s).length) = [7,7,7,8] := by
  decide +kernel

private theorem checked : normalized.all check = true := by decide +kernel

theorem reduce (a b c u v w : Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2) (hu : u < 2) (hv : v < 4) (hw : w < 2) :
    ∃ r : Witness, r.source ∈ representatives ∧ r.perm.Perm [0,1,2,3] ∧
      ((cells r.source).map (image r)).Nodup ∧
      ∀ x ∈ cells r.source, image r x ∈ cells ⟨a,b,c,u,v,w⟩ := by
  let s : Layout := ⟨a,b,c,u,v,w⟩
  have mem : s ∈ normalized := by
    unfold normalized
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
      List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb,
      List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
      List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu,
      List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv,
      List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩⟩⟩⟩⟩⟩
  have this := List.all_eq_true.mp checked s mem
  unfold check at this
  obtain ⟨good, sub⟩ := Bool.and_eq_true_iff.mp this
  obtain ⟨rep, perm, inj⟩ := of_decide_eq_true good
  exact ⟨entry s, rep, perm, inj,
    fun x hx => of_decide_eq_true (List.all_eq_true.mp sub x hx)⟩

#print axioms OddCover.Grid.reduce
end OddCover.Grid
