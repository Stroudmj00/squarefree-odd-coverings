import Audit.WideEndpoints

/-! The exceptional prime 5 needs only a two by two grid.
Move the possible hit at 15 to the origin. -/
namespace OddCover.Five
open OddCover.Grid OddCover.Stride OddCover.Low
set_option maxHeartbeats 600000

def cells : List Cell := [⟨0,1,0⟩,⟨1,0,0⟩,⟨1,1,0⟩]

theorem cell_info {x : Cell} (m : x ∈ Five.cells) :
    x.i < 2 ∧ x.j < 2 ∧ (x.i ≠ 0 ∨ x.j ≠ 0) := by
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> decide

structure Axes (C : List Row) where
  i : Nat → Nat
  j : Nat → Nat
  left : Picks C 3 2 i
  right : Picks C 5 2 j
  u : ∀ a, a < 2 → i a = code C 15 % 3 → a ≤ 0
  v : ∀ a, a < 2 → j a = code C 15 % 5 → a ≤ 0

variable {C : List Row}

theorem setup (ok : Allowed 5 C) (few : Uses 5 C ≤ 3) : Nonempty (Five.Axes C) := by
  have := unique_count (m := 3) ok (by decide)
  obtain ⟨_,a⟩ := select C 3 2 (by omega)
  obtain ⟨_,b⟩ := select C 5 2 (by omega)
  obtain ⟨i,pi,_,_,u⟩ := prefer a 0 (by decide) (code C 15 % 3)
  obtain ⟨j,pj,_,_,v⟩ := prefer b 0 (by decide) (code C 15 % 5)
  exact ⟨⟨i,j,pi,pj,u,v⟩⟩

def phase (F : Five.Axes C) (x : Cell) : Int :=
  10*(F.i x.i : Int)+6*(F.j x.j : Int)

theorem digits (F : Five.Axes C) {x : Cell} (hx : x ∈ Five.cells) {t : Int}
    {r : Row} (hit : Hits (phase F x + 15*t) r) :
    (3 ∣ r.modulus → F.i x.i = r.residue % 3) ∧
    (5 ∣ r.modulus → F.j x.j = r.residue % 5) := by
  have := F.left.lt _ (cell_info hx).1
  have := F.right.lt _ (cell_info hx).2.1
  have i : (phase F x + 15*t) % 3 = (F.i x.i : Int) := by unfold phase;omega
  have j : (phase F x + 15*t) % 5 = (F.j x.j : Int) := by unfold phase;omega
  exact ⟨fun h => Int.natCast_inj.mp (i.symm.trans (digit_of_hit hit h)),
    fun h => Int.natCast_inj.mp (j.symm.trans (digit_of_hit hit h))⟩

theorem low {n : Nat} (dv : n ∣ 15) : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15 := by
  have test : ((List.range 16).all fun d =>
    decide (d ∣ 15 → d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15)) = true := by decide +kernel
  have := Nat.le_of_dvd (by decide : 0 < 15) dv
  exact of_decide_eq_true (List.all_eq_true.mp test n (List.mem_range.mpr (by omega))) dv

theorem survives (ok : Allowed 5 C) (F : Five.Axes C) {x : Cell} (hx : x ∈ Five.cells)
    {t : Int} {r : Row} (mem : r ∈ C) (hit : Hits (phase F x + 15*t) r) :
    ¬ r.modulus ∣ 15 := by
  obtain ⟨hi,hj,out⟩ := cell_info hx
  obtain ⟨i,j⟩ := Five.digits F hx hit
  intro dv
  rcases low dv with e|e|e|e
  · have := (ok.1 r mem).1;omega
  · exact F.left.free _ hi r mem e (i (by rw [e];decide))
  · exact F.right.free _ hj r mem e (j (by rw [e];decide))
  have det := determined ok mem e (by decide)
  rw [det] at i j
  have := F.u _ hi (i (by rw [e];decide))
  have := F.v _ hj (j (by rw [e];decide))
  omega

theorem projected (ok : Allowed 5 C) (cov : Covers C) (F : Five.Axes C)
    {x : Cell} (hx : x ∈ Five.cells) :
    TailRows 15 (Stride.restrictTo 15 C (phase F x)) ∧ Covers (Stride.restrictTo 15 C (phase F x)) := by
  have initial : TailRows 1 C := fun r hr =>
    ⟨(ok.1 r hr).1,(ok.1 r hr).2.1,(ok.1 r hr).2.2,Nat.coprime_one_right _⟩
  refine ⟨restrict_tail 15 initial _,restrict_cover 15 initial ?_⟩
  intro t
  obtain ⟨r,mem,hit⟩ := cov (phase F x + 15*t)
  exact ⟨r,mem,survives ok F hx mem hit,hit⟩

end OddCover.Five
