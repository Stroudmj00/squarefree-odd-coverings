import Audit.Grid
import Audit.Select

/-!
Starting with arbitrary rows over the integers, obtain a copy of a
representative grid such that all its progressions must be covered by
rows using some prime other than 3, 5 or 7. No upper bound on any
modulus, period, number of rows, or number of prime factors is assumed.
-/
namespace OddCover.Low
open OddCover.Grid

structure Axes (C : List Row) where
  i : Nat → Nat
  j : Nat → Nat
  k : Nat → Nat
  left : Picks C 3 2 i
  middle : Picks C 5 4 j
  right : Picks C 7 2 k

variable {C : List Row}

structure Normal (F : Axes C) (s : Layout) : Prop where
  ia : s.a < 2
  jb : s.b < 2
  kc : s.c < 2
  iu : s.u < 2
  jv : s.v < 4
  kw : s.w < 2
  m15i : ∀ i, i < 2 → F.i i = code C 15 % 3 → i = 0
  m15j : ∀ j, j < 4 → F.j j = code C 15 % 5 → j = 0
  m21i : ∀ i, i < 2 → F.i i = code C 21 % 3 → i = s.a
  m21k : ∀ k, k < 2 → F.k k = code C 21 % 7 → k = 0
  m35j : ∀ j, j < 4 → F.j j = code C 35 % 5 → j = s.b
  m35k : ∀ k, k < 2 → F.k k = code C 35 % 7 → k = s.c
  m105i : ∀ i, i < 2 → F.i i = code C 105 % 3 → i = s.u
  m105j : ∀ j, j < 4 → F.j j = code C 105 % 5 → j = s.v
  m105k : ∀ k, k < 2 → F.k k = code C 105 % 7 → k = s.w

theorem normalize (ok : Allowed 7 C) (few : Uses 7 C ≤ 5) :
    ∃ (F : Axes C) (s : Layout), Normal F s := by
  have cap3 := unique_count (m := 3) ok (by decide)
  have cap5 := unique_count (m := 5) ok (by decide)
  obtain ⟨i₀, pi₀⟩ := select C 3 2 (by omega)
  obtain ⟨j₀, pj₀⟩ := select C 5 4 (by omega)
  obtain ⟨k₀, pk₀⟩ := select C 7 2 (by omega)
  obtain ⟨i, pi, h15i, _⟩ := prefer_two pi₀ (by decide) (code C 15 % 3) 0
  obtain ⟨j, pj, h15j, h35⟩ := prefer_two pj₀ (by decide) (code C 15 % 5) (code C 35 % 5)
  obtain ⟨k, pk, h21k, _⟩ := prefer_two pk₀ (by decide) (code C 21 % 7) 0
  obtain ⟨a, ha, h21i⟩ := locate pi (code C 21 % 3) 2 (by decide) (fun _ lt _ => lt)
  obtain ⟨b, hb, h35j⟩ := locate pj (code C 35 % 5) 2 (by decide) h35
  obtain ⟨c, hc, h35k⟩ := locate pk (code C 35 % 7) 2 (by decide) (fun _ lt _ => lt)
  obtain ⟨u, hu, h105i⟩ := locate pi (code C 105 % 3) 2 (by decide) (fun _ lt _ => lt)
  obtain ⟨v, hv, h105j⟩ := locate pj (code C 105 % 5) 4 (by decide) (fun _ lt _ => lt)
  obtain ⟨w, hw, h105k⟩ := locate pk (code C 105 % 7) 2 (by decide) (fun _ lt _ => lt)
  exact ⟨⟨i,j,k,pi,pj,pk⟩, ⟨a,b,c,u,v,w⟩,
    ha,hb,hc,hu,hv,hw,h15i,h15j,h21i,h21k,h35j,h35k,h105i,h105j,h105k⟩

theorem box_bounds {x : Cell} (h : x ∈ box) : x.i < 2 ∧ x.j < 4 ∧ x.k < 2 := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp hi, List.mem_range.mp hj, List.mem_range.mp hk⟩

def base (F : Axes C) (x : Cell) : Int :=
  70 * (F.i x.i : Int) + 21 * (F.j x.j : Int) + 15 * (F.k x.k : Int)

theorem digits (F : Axes C) {x : Cell} (h : x ∈ box) (t : Int) :
    (base F x + 105*t) % 3 = (F.i x.i : Int) ∧
    (base F x + 105*t) % 5 = (F.j x.j : Int) ∧
    (base F x + 105*t) % 7 = (F.k x.k : Int) := by
  obtain ⟨hi,hj,hk⟩ := box_bounds h
  have := F.left.lt _ hi
  have := F.middle.lt _ hj
  have := F.right.lt _ hk
  unfold base
  constructor
  · omega
  constructor <;> omega

theorem low_cases (m : Nat) (hd : m ∣ 105) (hm : 1 < m) :
    m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 15 ∨ m = 21 ∨ m = 35 ∨ m = 105 := by
  have tab : ((List.range 106).all fun n => decide ((n ∣ 105) → 1 < n →
      n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 15 ∨ n = 21 ∨ n = 35 ∨ n = 105)) = true :=
    by decide +kernel
  have hle := Nat.le_of_dvd (by decide : 0 < 105) hd
  exact (of_decide_eq_true (List.all_eq_true.mp tab m (List.mem_range.mpr (by omega)))) hd hm

theorem survives_low (ok : Allowed 7 C) {F : Axes C} {s : Layout}
    (normal : Normal F s) {x : Cell} (cell : x ∈ cells s) (t : Int)
    {r : Row} (mem : r ∈ C) (hit : Hits (base F x + 105*t) r) :
    ¬ r.modulus ∣ 105 := by
  intro dvd
  obtain ⟨inbox, alive⟩ := List.mem_filter.mp cell
  obtain ⟨hi,hj,hk⟩ := box_bounds inbox
  obtain ⟨di,dj,dk⟩ := digits F inbox t
  have ei (h : 3 ∣ r.modulus) : F.i x.i = r.residue % 3 :=
    Int.natCast_inj.mp (di.symm.trans (digit_of_hit hit h))
  have ej (h : 5 ∣ r.modulus) : F.j x.j = r.residue % 5 :=
    Int.natCast_inj.mp (dj.symm.trans (digit_of_hit hit h))
  have ek (h : 7 ∣ r.modulus) : F.k x.k = r.residue % 7 :=
    Int.natCast_inj.mp (dk.symm.trans (digit_of_hit hit h))
  rcases low_cases _ dvd (ok.1 _ mem).1 with h|h|h|h|h|h|h
  · exact F.left.free _ hi r mem h (ei (by rw [h]; decide))
  · exact F.middle.free _ hj r mem h (ej (by rw [h]; decide))
  · exact F.right.free _ hk r mem h (ek (by rw [h]; decide))
  · have key := determined ok mem h (by decide)
    rw [key] at ei ej
    have l := normal.m15i _ hi (ei (by rw [h]; decide))
    have m := normal.m15j _ hj (ej (by rw [h]; decide))
    simp [survives,l,m] at alive
  · have key := determined ok mem h (by decide)
    rw [key] at ei ek
    have l := normal.m21i _ hi (ei (by rw [h]; decide))
    have n := normal.m21k _ hk (ek (by rw [h]; decide))
    simp [survives,l,n] at alive
  · have key := determined ok mem h (by decide)
    rw [key] at ej ek
    have m := normal.m35j _ hj (ej (by rw [h]; decide))
    have n := normal.m35k _ hk (ek (by rw [h]; decide))
    simp [survives,m,n] at alive
  · have key := determined ok mem h (by decide)
    rw [key] at ei ej ek
    have l := normal.m105i _ hi (ei (by rw [h]; decide))
    have m := normal.m105j _ hj (ej (by rw [h]; decide))
    have n := normal.m105k _ hk (ek (by rw [h]; decide))
    simp [survives,l,m,n] at alive

/-- A five-use counterexample would have to cover all the arithmetic
progressions on an embedded template using the remaining moduli. -/
theorem reduce_cover (ok : Allowed 7 C) (cover : Covers C) (few : Uses 7 C ≤ 5) :
    ∃ (F : Axes C) (w : Witness), w.source ∈ representatives ∧
      w.perm.Perm [0,1,2,3] ∧ ((cells w.source).map (image w)).Nodup ∧
      ∀ x ∈ cells w.source, image w x ∈ box ∧
        ∀ t : Int, ∃ r ∈ C, ¬ r.modulus ∣ 105 ∧ Hits (base F (image w x) + 105*t) r := by
  obtain ⟨F,s,n⟩ := normalize ok few
  obtain ⟨w,rep,p,disjoint,into⟩ :=
    Grid.reduce _ _ _ _ _ _ n.ia n.jb n.kc n.iu n.jv n.kw
  refine ⟨F,w,rep,p,disjoint,?_⟩
  intro x hx
  have live : image w x ∈ cells s := into x hx
  refine ⟨(List.mem_filter.mp live).1, ?_⟩
  intro t
  obtain ⟨r,hr,hit⟩ := cover (base F (image w x) + 105*t)
  exact ⟨r,hr,survives_low ok n live t hr hit,hit⟩

#print axioms OddCover.Low.reduce_cover
end OddCover.Low
