import Audit.WideRows

/-! Each high modulus is supported by at most one translate for each
of the eight divisors of 15p. The translates are fixed across cells. -/
namespace OddCover.Wide
open OddCover.Grid OddCover.Stride
variable {C : List Row} {p w : Nat}

noncomputable def column (p : Nat) (C : List Row) (b : Int) (d : Nat) : List Row :=
  (active (15*p) C b).filter fun r => high (15*p) r.modulus == d

theorem column_mem {b : Int} {r : Row} {d : Nat} :
    r ∈ column p C b d ↔ r ∈ C ∧ Ready (15*p) b r ∧ high (15*p) r.modulus = d := by
  simp [column, mem_active, and_assoc]

theorem column_count (p : Nat) (C : List Row) (b : Int) (d : Nat) :
    Uses d (restrictTo (15*p) C b) = (column p C b d).length := by
  unfold Uses restrictTo
  rw [List.count_eq_length_filter, List.map_map, List.filter_map, List.length_map]
  rfl

theorem outside {b : Int} {r : Row} (ready : Ready (15*p) b r) : r.modulus ≠ p :=
  fun h => ready.1 (by rw [h];exact Nat.dvd_mul_left _ _)

theorem part_injective {exception : Nat} (dv : exception ∣ 15*p) (ok : Allowed exception C) (b : Int) (d : Nat) :
    ((column p C b d).map fun r => part (15*p) r.modulus).Nodup := by
  have ss : (column p C b d).Sublist C := by
    classical
    exact List.Sublist.trans List.filter_sublist List.filter_sublist
  have keep : ((column p C b d).map Row.modulus).filter (fun k => k != exception) =
      (column p C b d).map Row.modulus := by
    apply List.filter_eq_self.mpr
    intro k hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
    exact bne_iff_ne.mpr (fun e => (column_mem.mp hr).2.1.1 (by rw [e];exact dv))
  have ds := List.Nodup.sublist ((ss.map Row.modulus).filter (fun k => k != exception)) ok.2
  rw [keep] at ds
  unfold List.Nodup at ds ⊢
  rw [List.pairwise_map] at ds ⊢
  refine List.Pairwise.imp_of_mem ?_ ds
  intro r s hr hs neq eq
  apply neq
  have fr := factor (15*p) r.modulus
  have fs := factor (15*p) s.modulus
  rw [(column_mem.mp hr).2.2, eq] at fr
  rw [(column_mem.mp hs).2.2] at fs
  exact fr.symm.trans fs

structure Stencil where
  one : Cell
  xy : Cell
  xz : Cell
  yz : Cell
  xyz : Cell

def bit (b : Bool) : Nat := if b then 1 else 0

def R (y x : Cell) := bit (x.i == y.i) + bit (x.j == y.j) + bit (x.k == y.k)
def IJ (y x : Cell) := x.i == y.i && x.j == y.j
def IK (y x : Cell) := x.i == y.i && x.k == y.k
def JK (y x : Cell) := x.j == y.j && x.k == y.k
def P (s : Stencil) (x : Cell) := bit (IJ s.xy x) + bit (IK s.xz x) + bit (JK s.yz x)
def T (y x : Cell) := bit (x == y)
def load (s : Stencil) (x : Cell) : Nat := 1 + R s.one x + P s x + T s.xyz x
def flag (e : Nat) (b : Bool) : List Nat := if b then [e] else []
def menu (p : Nat) (s : Stencil) (x : Cell) : List Nat :=
  [1] ++ flag 3 (x.i == s.one.i) ++ flag 5 (x.j == s.one.j) ++ flag p (x.k == s.one.k)
    ++ flag 15 (IJ s.xy x) ++ flag (3*p) (IK s.xz x) ++ flag (5*p) (JK s.yz x)
    ++ flag (15*p) (x == s.xyz)

theorem length_menu (p : Nat) (s : Stencil) (x : Cell) :
    (menu p s x).length = load s x := by
  have len (e : Nat) (b : Bool) : (flag e b).length = bit b := by cases b <;> rfl
  simp only [menu,List.length_append,len,load,R,P,T,List.length_cons,List.length_nil]
  omega

def realize (p : Nat) (z : Nat → Cell) : Stencil :=
  ⟨⟨(z 3).i,(z 5).j,(z p).k⟩,z 15,z (3*p),z (5*p),z (15*p)⟩

theorem menu_mem (hp : IsOddPrime p) (big : 7 ≤ p) (z : Nat → Cell) {e : Nat}
    {x : Cell} (dv : e ∣ 15*p)
    (i : 3 ∣ e → x.i = (z e).i) (j : 5 ∣ e → x.j = (z e).j)
    (k : p ∣ e → x.k = (z e).k) : e ∈ menu p (realize p z) x := by
  have flag_mem (n m : Nat) (b : Bool) : n ∈ flag m b ↔ n = m ∧ b = true := by
    cases b <;> simp [flag]
  simp only [menu,List.mem_append,List.mem_singleton,flag_mem,realize,IJ,IK,JK,
    Bool.and_eq_true,beq_iff_eq]
  rcases factor_cases hp big dv with h|h|h|h|h|h|h|h <;> subst e
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl rfl))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨rfl,i (by decide)⟩))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨rfl,j (by decide)⟩)))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨rfl,k (Nat.dvd_refl _)⟩))))
  · exact .inl (.inl (.inl (.inr ⟨rfl,i (by decide),j (by decide)⟩)))
  · exact .inl (.inl (.inr ⟨rfl,i (Nat.dvd_mul_right _ _),k (Nat.dvd_mul_left _ _)⟩))
  · exact .inl (.inr ⟨rfl,j (Nat.dvd_mul_right _ _),k (Nat.dvd_mul_left _ _)⟩)
  · refine .inr ⟨rfl,?_⟩
    have xi := i (by omega)
    have xj := j (by omega)
    have xk := k (Nat.dvd_mul_left _ _)
    exact (show Cell.mk x.i x.j x.k = Cell.mk (z (15*p)).i (z (15*p)).j (z (15*p)).k by rw [xi,xj,xk])

theorem stencil (hp : IsOddPrime p) (big : 7 ≤ p) (ok : Allowed p C)
    (hw : Width w) (F : Wide.Axes C p w) (d : Nat) :
    ∃ s : Stencil, s.one ∈ Wide.box w ∧
      ∀ x ∈ Wide.box w, Uses d (restrictTo (15*p) C (phase F x)) ≤ load s x := by
  have width : 2 ≤ w := by unfold Width at hw;omega
  have loc (e : Nat) : ∃ z ∈ Wide.box w,
      (∀ i, i < 2 → F.i i = Low.code C (d*e) % 3 → i = z.i) ∧
      (∀ j, j < 4 → F.j j = Low.code C (d*e) % 5 → j = z.j) ∧
      (∀ k, k < w → F.k k = Low.code C (d*e) % p → k = z.k) := by
    obtain ⟨i,hi,ei⟩ := Low.locate F.left (Low.code C (d*e) % 3) 2 (by decide) (fun _ h _ => h)
    obtain ⟨j,hj,ej⟩ := Low.locate F.middle (Low.code C (d*e) % 5) 4 (by decide) (fun _ h _ => h)
    obtain ⟨k,hk,ek⟩ := Low.locate F.right (Low.code C (d*e) % p) w (by omega) (fun _ h _ => h)
    exact ⟨⟨i,j,k⟩,Wide.mem_box.mpr ⟨hi,hj,hk⟩,ei,ej,ek⟩
  let z (e : Nat) := (loc e).choose
  have spec (e : Nat) := (loc e).choose_spec
  refine ⟨realize p z,Wide.mem_box.mpr ⟨(Wide.mem_box.mp (spec 3).1).1,
    (Wide.mem_box.mp (spec 5).1).2.1,(Wide.mem_box.mp (spec p).1).2.2⟩,?_⟩
  intro x hx
  rw [column_count, ← List.length_map (fun r : Row => part (15*p) r.modulus), ← length_menu p]
  apply Low.length_of_subset (part_injective (Nat.dvd_mul_left p 15) ok _ _)
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨mem,ready,key⟩ := column_mem.mp hr
  have prod := factor (15*p) r.modulus
  rw [key] at prod
  have det := Low.determined ok mem prod.symm (by rw [prod]; exact outside ready)
  obtain ⟨t,hit⟩ := ready.2
  obtain ⟨di,dj,dk⟩ := Wide.digits F hx t
  obtain ⟨hi,hj,hk⟩ := Wide.mem_box.mp hx
  obtain ⟨_,a,b,c⟩ := spec (part (15*p) r.modulus)
  exact menu_mem hp big z (part_dvd _ _)
    (fun h => a _ hi (by rw [← det];exact Int.natCast_inj.mp (di.symm.trans (Low.digit_of_hit hit
      (Nat.dvd_trans h (Nat.gcd_dvd_left _ _))))))
    (fun h => b _ hj (by rw [← det];exact Int.natCast_inj.mp (dj.symm.trans (Low.digit_of_hit hit
      (Nat.dvd_trans h (Nat.gcd_dvd_left _ _))))))
    (fun h => c _ hk (by rw [← det];exact Int.natCast_inj.mp (dk.symm.trans (Low.digit_of_hit hit
      (Nat.dvd_trans h (Nat.gcd_dvd_left _ _))))))

end OddCover.Wide
