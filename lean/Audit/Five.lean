import Audit.FiveProjection

/-! The benchmark [4,2,2] is enough when 5 is the exceptional prime. -/
namespace OddCover.Five
open OddCover.Grid OddCover.Stride OddCover.Low OddCover.Compare OddCover.Recursion
set_option maxHeartbeats 850000

def options (a b u v : Nat) (x : Cell) : List Nat :=
  [1] ++ Wide.flag 3 (x.i == a) ++ Wide.flag 5 (x.j == b)
      ++ Wide.flag 15 (x.i == u && x.j == v)

def bound (a b u v : Nat) (x : Cell) := (options a b u v x).length

theorem column_bound {C : List Row} (ok : Allowed 5 C) (F : Five.Axes C) (d : Nat) :
    ∃ a b u v : Nat, a < 2 ∧ b < 2 ∧ u < 2 ∧ v < 2 ∧
      ∀ x ∈ Five.cells, Uses d (Stride.restrictTo 15 C (phase F x)) ≤ bound a b u v x := by
  obtain ⟨a,ha,ea⟩ := locate F.left (code C (d*3) % 3) 2 (by decide) (fun _ h _ => h)
  obtain ⟨b,hb,eb⟩ := locate F.right (code C (d*5) % 5) 2 (by decide) (fun _ h _ => h)
  obtain ⟨u,hu,eu⟩ := locate F.left (code C (d*15) % 3) 2 (by decide) (fun _ h _ => h)
  obtain ⟨v,hv,ev⟩ := locate F.right (code C (d*15) % 5) 2 (by decide) (fun _ h _ => h)
  refine ⟨a,b,u,v,ha,hb,hu,hv,?_⟩
  intro x hx
  have cnt : Uses d (Stride.restrictTo 15 C (phase F x)) =
      (Wide.column 1 C (phase F x) d).length := Wide.column_count 1 _ _ _
  rw [cnt,← List.length_map (fun r : Row => Stride.part (15*1) r.modulus)]
  apply length_of_subset (Wide.part_injective (p := 1) (by decide) ok _ _)
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨mem,ready,key⟩ := Wide.column_mem.mp hr
  have prod := Stride.factor (15*1) r.modulus
  rw [key] at prod
  have ne : r.modulus ≠ 5 := fun h => ready.1 (by rw [h];decide)
  have det := determined ok mem prod.symm (by rw [prod];exact ne)
  obtain ⟨t,hit⟩ := ready.2
  obtain ⟨i,j⟩ := Five.digits F hx hit
  rw [det] at i j
  obtain ⟨hi,hj,_⟩ := cell_info hx
  have flag (n m : Nat) (z : Bool) : n ∈ Wide.flag m z ↔ n = m ∧ z = true := by
    cases z <;> simp [Wide.flag]
  have sub := Nat.gcd_dvd_left r.modulus (15*1)
  change Stride.part (15*1) r.modulus ∣ _ at sub
  simp only [options,List.mem_append,List.mem_singleton,flag,Bool.and_eq_true,beq_iff_eq]
  rcases low (Stride.part_dvd (15*1) r.modulus) with h|h|h|h
  · exact .inl (.inl (.inl h))
  · rw [h] at sub i
    exact .inl (.inl (.inr ⟨h,ea _ hi (i sub)⟩))
  · rw [h] at sub j
    exact .inl (.inr ⟨h,eb _ hj (j sub)⟩)
  · rw [h] at sub i j
    exact .inr ⟨h,eu _ hi (i (Nat.dvd_trans (by decide : 3 ∣ 15) sub)),
      ev _ hj (j (Nat.dvd_trans (by decide : 5 ∣ 15) sub))⟩

def L : List Nat := [4,2,2]

def test : Bool :=
  (List.range 2).all fun a => (List.range 2).all fun b =>
    (List.range 2).all fun u => (List.range 2).all fun v => (List.range 5).all fun j =>
      decide (Wide.mass Five.cells (fun x => bound a b u v x - j) ≤ excess L j)

theorem checked : test = true := by decide +kernel

theorem hinge_bound {a b u v : Nat} (ha : a < 2) (hb : b < 2) (hu : u < 2) (hv : v < 2)
    (j : Nat) : Wide.mass Five.cells (fun x => bound a b u v x - j) ≤ excess L j := by
  have i := List.all_eq_true.mp checked a (List.mem_range.mpr ha)
  have k := List.all_eq_true.mp i b (List.mem_range.mpr hb)
  have l := List.all_eq_true.mp k u (List.mem_range.mpr hu)
  have h := List.all_eq_true.mp l v (List.mem_range.mpr hv)
  have ub := of_decide_eq_true (List.all_eq_true.mp h (min j 4) (List.mem_range.mpr (by omega)))
  by_cases small : j ≤ 4
  · rwa [Nat.min_eq_left small] at ub
  rw [Nat.min_eq_right (by omega : 4 ≤ j)] at ub
  have red : Wide.mass Five.cells (fun x => bound a b u v x - j) ≤
      Wide.mass Five.cells (fun x => bound a b u v x - 4) := Wide.mono (by intros;omega)
  have z : excess L 4 = 0 := by decide +kernel
  omega

theorem lower {ps : List Nat} {t : Nat → Nat} (s : Schedule 15 20 ps t)
    (fit : Wide.Fits 5 (diagonal 20 t ps)) : LowerBound 5 4 := by
  intro C ok cover
  by_cases few : Uses 5 C ≤ 3
  · obtain ⟨F⟩ := setup ok few
    let rows := fun x => Stride.restrictTo 15 C (phase F x)
    have valid : ∀ R ∈ Five.cells.map rows, TailRows 15 R ∧ Covers R := by
      intro R h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact Five.projected ok cover F hx
    have major (d j : Nat) : hinge ((Five.cells.map rows).map counts) d j ≤ excess L j := by
      obtain ⟨a,b,u,v,ha,hb,hu,hv,h⟩ := column_bound ok F d
      apply Nat.le_trans _ (hinge_bound ha hb hu hv j)
      unfold hinge
      rw [List.map_map,List.map_map]
      exact Wide.mono (S := Five.cells) (f := fun x => Uses d (rows x) - j)
        (g := fun x => bound a b u v x - j) (fun _ hx => Nat.sub_le_sub_right (h _ hx) j)
    have len : (Five.cells.map rows).length = L.length := by rw [List.length_map];rfl
    have low := comparison s _ valid L len major
    rw [len] at low
    have up : ∀ n ∈ L, (Signs.unit : Rat)*diagonal 20 t ps n ≤ Wide.limit 5 n := by
      intro n hn
      simp [L] at hn
      exact fit _ (by omega)
    have strict : (L.map (Wide.limit 5)).sum < Signs.unit * L.length := by decide +kernel
    have u := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left low
      (show 0 ≤ (Signs.unit : Rat) from Rat.natCast_nonneg)) (Wide.sum_le _ _ up)
    have lt := Rat.natCast_lt_natCast.mpr strict
    rw [Rat.natCast_mul] at lt
    exact ((Rat.not_lt.mpr u) lt).elim
  omega

#print axioms OddCover.Five.lower
end OddCover.Five
