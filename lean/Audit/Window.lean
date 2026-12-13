import Audit.Prune

/-! Exact rectangle sizes at the two anchored primes. Overlapping hits are
counted with multiplicity and the survivors can be trimmed to exact size. -/
namespace OddCover.Anchor
open OddCover.Low OddCover.Grid

def grid (is js : List Nat) := is.flatMap fun i => js.map (Prod.mk i)

theorem in_grid {i j : Nat} {is js : List Nat} :
    (i,j) ∈ grid is js ↔ i ∈ is ∧ j ∈ js := by
  simp [grid]

theorem grid_size (is js : List Nat) : (grid is js).length = is.length * js.length := by
  induction is with
  | nil => simp [grid]
  | cons i is ih =>
    change ((js.map (Prod.mk i)) ++ grid is js).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem grid_distinct {is js : List Nat} (hi : is.Nodup) (hj : js.Nodup) :
    (grid is js).Nodup := by
  induction is with
  | nil => simp [grid]
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp hi
    change ((js.map (Prod.mk i)) ++ grid is js).Nodup
    refine List.nodup_append.mpr ⟨?_,ih rest,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h eq => h (congrArg Prod.snd eq)) hj
    · intro a ha b hb eq
      subst b
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact fresh (in_grid.mp hb).1

theorem keep_free {α : Type} [DecidableEq α] (xs blocked : List α)
    (nd : xs.Nodup) (k : Nat) (enough : k + blocked.length ≤ xs.length) :
    ∃ ys : List α, ys.Nodup ∧ ys.length = k ∧ ∀ y ∈ ys, y ∈ xs ∧ y ∉ blocked := by
  obtain ⟨ys,uniq,len,mem⟩ := spare xs blocked nd
  exact ⟨ys.take k,List.Nodup.sublist (List.take_sublist _ _) uniq,
    by rw [List.length_take, Nat.min_eq_left (by omega)],
    fun y hy => mem y (List.mem_of_mem_take hy)⟩

def Free (R : List Row) (p : Nat) (is : List Nat) : Prop :=
  ∀ i ∈ is, i < p ∧ ∀ r ∈ R, r.modulus = p → i ≠ r.residue % p

theorem digit_list (R : List Row) (p k : Nat) (h : k + Uses p R ≤ p) :
    ∃ is : List Nat, is.Nodup ∧ is.length = k ∧ Free R p is := by
  obtain ⟨is,nd,len,valid⟩ := keep_free (List.range p)
    ((rowsAt R p).map fun r => r.residue % p) List.nodup_range k
    (by rw [List.length_map,rows_length,List.length_range];exact h)
  refine ⟨is,nd,len,?_⟩
  intro i hi
  obtain ⟨mem,free⟩ := valid i hi
  exact ⟨List.mem_range.mp mem,fun r hr eq h' =>
    free (List.mem_map.mpr ⟨r,rows_mem.mpr ⟨hr,eq⟩,h'.symm⟩)⟩

def point (r : Row) := (r.residue % 11,r.residue % 13)
def phase (i j : Nat) : Int := 78 * (i : Int) + 66 * (j : Int)

theorem factors143 (n : Nat) (hd : n ∣ 143) (gt : 1 < n) :
    n = 11 ∨ n = 13 ∨ n = 143 := by
  have tab : ((List.range 144).all fun m => decide ((m ∣ 143) → 1 < m →
      m = 11 ∨ m = 13 ∨ m = 143)) = true := by decide +kernel
  have := Nat.le_of_dvd (by decide : 0 < 143) hd
  exact (of_decide_eq_true (List.all_eq_true.mp tab n (List.mem_range.mpr (by omega)))) hd gt

structure Window (R : List Row) (x y z : Nat) where
  is : List Nat
  js : List Nat
  live : List (Nat × Nat)
  di : is.Nodup
  dj : js.Nodup
  du : live.Nodup
  ni : is.length = 11 - x
  nj : js.length = 13 - y
  nu : live.length + z = is.length * js.length
  fi : Free R 11 is
  fj : Free R 13 js
  valid : ∀ u ∈ live, u ∈ grid is js ∧ u ∉ (rowsAt R 143).map point

variable {R : List Row} {x y z : Nat}

theorem make_window (hx : Uses 11 R ≤ x ∧ x ≤ 8) (hy : Uses 13 R ≤ y ∧ y ≤ 8)
    (hz : Uses 143 R ≤ z ∧ z ≤ 8) : Nonempty (Window R x y z) := by
  obtain ⟨is,di,ni,fi⟩ := digit_list R 11 (11-x) (by omega)
  obtain ⟨js,dj,nj,fj⟩ := digit_list R 13 (13-y) (by omega)
  have big : 3 * 5 ≤ is.length * js.length :=
    Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨live,du,nu,valid⟩ := keep_free (grid is js) ((rowsAt R 143).map point)
    (grid_distinct di dj) (is.length * js.length - z)
    (by rw [grid_size,List.length_map,rows_length]; omega)
  exact ⟨⟨is,js,live,di,dj,du,ni,nj,by omega,fi,fj,valid⟩⟩

theorem Window.survives (W : Window R x y z) (later : Later R) (cov : Covers R)
    {i j : Nat} (live : (i,j) ∈ W.live) (t : Int) :
    ∃ r ∈ R, ¬ r.modulus ∣ 143 ∧ Hits (phase i j + 143*t) r := by
  obtain ⟨inside,notHit⟩ := W.valid _ live
  obtain ⟨hi,hj⟩ := in_grid.mp inside
  obtain ⟨li,fi⟩ := W.fi _ hi
  obtain ⟨lj,fj⟩ := W.fj _ hj
  have ei : (phase i j + 143*t) % 11 = (i : Int) := by unfold phase; omega
  have ej : (phase i j + 143*t) % 13 = (j : Int) := by unfold phase; omega
  obtain ⟨r,hr,hit⟩ := cov (phase i j + 143*t)
  refine ⟨r,hr,?_,hit⟩
  intro hd
  have ai : 11 ∣ r.modulus → i = r.residue % 11 :=
    fun h => Int.natCast_inj.mp (ei.symm.trans (digit_of_hit hit h))
  have aj : 13 ∣ r.modulus → j = r.residue % 13 :=
    fun h => Int.natCast_inj.mp (ej.symm.trans (digit_of_hit hit h))
  rcases factors143 _ hd (later r hr).1 with h|h|h
  · exact fi r hr h (ai (by rw [h];decide))
  · exact fj r hr h (aj (by rw [h];decide))
  · exact notHit (List.mem_map.mpr ⟨r,rows_mem.mpr ⟨hr,h⟩,Prod.ext
      (ai (by rw [h];decide)).symm (aj (by rw [h];decide)).symm⟩)

theorem contributes_one {H : List Cell} {v : Profile} {es : List Nat}
    (hv : v ∈ patterns H es) (one : 1 ∈ es) (c : Cell) : 1 ≤ v c := by
  induction es generalizing v with
  | nil => simp at one
  | cons e es ih =>
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    unfold addMask
    rcases List.mem_cons.mp one with h | h
    · subst e
      have yes : shared 1 c p :=
        ⟨fun h => False.elim ((by decide : ¬ 3 ∣ 1) h),
         fun h => False.elim ((by decide : ¬ 5 ∣ 1) h),
         fun h => False.elim ((by decide : ¬ 7 ∣ 1) h)⟩
      rw [if_pos yes]
      omega
    · have := ih hu h
      split <;> omega

theorem positive_candidate {s : Layout} {v : Profile} (h : v ∈ Candidates s) (c : Cell) :
    1 ≤ v c := contributes_one (candidate_maximal h).1 (by decide) c

theorem necessary_windows {C : List Row} (ok : Allowed 7 C) (cover : Covers C)
    (few : Uses 7 C ≤ 5) :
    ∃ s ∈ representatives, ∃ R : Cell → List Row,
      (∀ d : Nat, ∃ v ∈ Candidates s, ∀ c ∈ cells s, Uses d (R c) ≤ v c ∧ v c ≤ 8) ∧
      ∃ X ∈ Candidates s, ∃ Y ∈ Candidates s, ∃ Z ∈ Candidates s,
      ∀ c ∈ cells s, Later (R c) ∧ Covers (R c) ∧
        1 ≤ Z c ∧ Z c ≤ 8 ∧ X c ≤ 8 ∧ Y c ≤ 8 ∧
        ∃ W : Window (R c) (X c) (Y c) (Z c), 7 ≤ W.live.length ∧
          ∀ i j, (i,j) ∈ W.live → ∀ t : Int,
            ∃ r ∈ R c, ¬ r.modulus ∣ 143 ∧ Hits (phase i j + 143*t) r := by
  obtain ⟨s,rep,R,cov,bounds⟩ := necessary_candidates ok cover few
  obtain ⟨X,hx,xb⟩ := bounds 11
  obtain ⟨Y,hy,yb⟩ := bounds 13
  obtain ⟨Z,hz,zb⟩ := bounds 143
  refine ⟨s,rep,R,bounds,X,hx,Y,hy,Z,hz,?_⟩
  intro c hc
  obtain ⟨later,covered⟩ := cov c hc
  have a := xb c hc
  have b := yb c hc
  have zc := zb c hc
  obtain ⟨W⟩ := make_window a b zc
  refine ⟨later,covered,positive_candidate hz c,zc.2,a.2,b.2,W,?_,
    fun _ _ live => W.survives later covered live⟩
  have h := W.nu
  have hi := W.ni
  have hj := W.nj
  have : 3*5 ≤ W.is.length * W.js.length := Nat.mul_le_mul (by omega) (by omega)
  omega

#print axioms OddCover.Anchor.necessary_windows
end OddCover.Anchor
