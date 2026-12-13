import Audit.WideCRT
import Audit.Masks

/-! Normalize the three possible low lines. A missing row may be
represented by an arbitrary deletion, since only a necessary condition
for covering is sought. -/
namespace OddCover.Wide
open OddCover.Grid OddCover.Low OddCover.Stride

variable {C : List Row} {p w : Nat}

theorem box_distinct (hw : Width w) : (Wide.box w).Nodup := by
  rcases hw with rfl|rfl|rfl <;> decide +kernel

theorem belongs (hw : Width w) {a b c : Nat} {u x : Cell} (h : x ∈ live w a b c u) :
    x ∈ Wide.box w ∧ strip a b c x = true ∧ x ≠ u := by
  have nd := (box_distinct hw).sublist
    (show (openCells w a b c).Sublist (Wide.box w) from List.filter_sublist)
  obtain ⟨inbox,pass⟩ := List.mem_filter.mp (List.mem_of_mem_erase h)
  exact ⟨inbox,pass,fun e => nd.not_mem_erase (e ▸ h)⟩

structure Setup (F : Wide.Axes C p w) (a b c : Nat) (u : Cell) : Prop where
  l15i : ∀ i, i < 2 → F.i i = code C 15 % 3 → i = 0
  l15j : ∀ j, j < 4 → F.j j = code C 15 % 5 → j = 0
  l3pi : ∀ i, i < 2 → F.i i = code C (3*p) % 3 → i = a
  l3pk : ∀ k, k < w → F.k k = code C (3*p) % p → k = 0
  l5pj : ∀ j, j < 4 → F.j j = code C (5*p) % 5 → j = b
  l5pk : ∀ k, k < w → F.k k = code C (5*p) % p → k = c
  ui : ∀ i, i < 2 → F.i i = code C (15*p) % 3 → i = u.i
  uj : ∀ j, j < 4 → F.j j = code C (15*p) % 5 → j = u.j
  uk : ∀ k, k < w → F.k k = code C (15*p) % p → k = u.k

theorem setup (hp : IsOddPrime p) (big : 7 ≤ p) (ok : Allowed p C)
    (hw : Width w) (few : Uses p C + w ≤ p) :
    ∃ (F : Wide.Axes C p w) (a b c : Nat) (u : Cell), a < 2 ∧ b < 2 ∧ c < 2 ∧ Setup F a b c u := by
  have width : 2 ≤ w := by unfold Width at hw;omega
  have cap3 := unique_count (m := 3) ok (by omega)
  have cap5 := unique_count (m := 5) ok (by omega)
  obtain ⟨i₀, pi₀⟩ := select C 3 2 (by omega)
  obtain ⟨j₀, pj₀⟩ := select C 5 4 (by omega)
  obtain ⟨k₀, pk₀⟩ := select C p w few
  obtain ⟨i,pi,fi,li⟩ := prefer_two pi₀ (by decide) (code C 15 % 3) (code C (3*p) % 3)
  obtain ⟨j,pj,fj,lj⟩ := prefer_two pj₀ (by decide) (code C 15 % 5) (code C (5*p) % 5)
  obtain ⟨k,pk,fk,lk⟩ := prefer_two pk₀ width (code C (3*p) % p) (code C (5*p) % p)
  obtain ⟨a,ha,ea⟩ := locate pi _ 2 (by decide) li
  obtain ⟨b,hb,eb⟩ := locate pj _ 2 (by decide) lj
  obtain ⟨c,hc,ec⟩ := locate pk _ 2 (by decide) lk
  obtain ⟨r,_,er⟩ := locate pi (code C (15*p) % 3) 2 (by decide) (fun _ h _ => h)
  obtain ⟨s,_,es⟩ := locate pj (code C (15*p) % 5) 4 (by decide) (fun _ h _ => h)
  obtain ⟨t,_,et⟩ := locate pk (code C (15*p) % p) w (by omega) (fun _ h _ => h)
  obtain ⟨A,B,eq⟩ := bezout 15 p
  rw [(cop15 hp big).symm.gcd_eq_one] at eq
  exact ⟨⟨i,j,k,pi,pj,pk,A,B,eq⟩,a,b,c,⟨r,s,t⟩,ha,hb,hc,
    fi,fj,ea,fk,eb,ec,er,es,et⟩

theorem surviving (hp : IsOddPrime p) (big : 7 ≤ p) (ok : Allowed p C)
    {F : Wide.Axes C p w} {a b c : Nat} {u x : Cell} (norm : Setup F a b c u)
    (hw : Width w) (liveX : x ∈ live w a b c u) {r : Row} (mem : r ∈ C)
    {t : Int} (hit : Hits (phase F x + ((15*p : Nat) : Int)*t) r) :
    ¬ r.modulus ∣ (15*p) := by
  obtain ⟨bound,pass,ne⟩ := belongs hw liveX
  obtain ⟨hi,hj,hk⟩ := Wide.mem_box.mp bound
  obtain ⟨di,dj,dk⟩ := Wide.digits F bound t
  have i (h : 3 ∣ r.modulus) : F.i x.i = r.residue % 3 :=
    Int.natCast_inj.mp (di.symm.trans (digit_of_hit hit h))
  have j (h : 5 ∣ r.modulus) : F.j x.j = r.residue % 5 :=
    Int.natCast_inj.mp (dj.symm.trans (digit_of_hit hit h))
  have k (h : p ∣ r.modulus) : F.k x.k = r.residue % p :=
    Int.natCast_inj.mp (dk.symm.trans (digit_of_hit hit h))
  intro dv
  rcases factor_cases hp big dv with h|h|h|h|h|h|h|h
  · have := (ok.1 r mem).1; omega
  · exact F.left.free _ hi r mem h (i (by rw [h]; exact Nat.dvd_refl _))
  · exact F.middle.free _ hj r mem h (j (by rw [h]; exact Nat.dvd_refl _))
  · exact F.right.free _ hk r mem h (k (by rw [h]; exact Nat.dvd_refl _))
  · have np : 15 ≠ p := by
      intro eq
      subst p
      have := hp.2.2 3 (by decide)
      omega
    have key := determined ok mem h np
    rw [key] at i j
    have l := norm.l15i _ hi (i (by rw [h];decide))
    have m := norm.l15j _ hj (j (by rw [h];decide))
    simp [strip,l,m] at pass
  · have key := determined ok mem h (by omega)
    rw [key] at i k
    have l := norm.l3pi _ hi (i (by rw [h];exact Nat.dvd_mul_right _ _))
    have m := norm.l3pk _ hk (k (by rw [h];exact Nat.dvd_mul_left _ _))
    simp [strip,l,m] at pass
  · have key := determined ok mem h (by omega)
    rw [key] at j k
    have l := norm.l5pj _ hj (j (by rw [h];exact Nat.dvd_mul_right _ _))
    have m := norm.l5pk _ hk (k (by rw [h];exact Nat.dvd_mul_left _ _))
    simp [strip,l,m] at pass
  · have key := determined ok mem h (by omega)
    rw [key] at i j k
    have l := norm.ui _ hi (i (by rw [h];omega))
    have m := norm.uj _ hj (j (by rw [h];omega))
    have n := norm.uk _ hk (k (by rw [h];exact Nat.dvd_mul_left _ _))
    exact ne (by cases x;cases u;simp at *;omega)

theorem projected (hp : IsOddPrime p) (big : 7 ≤ p) (ok : Allowed p C) (cov : Covers C)
    {F : Wide.Axes C p w} {a b c : Nat} {u x : Cell} (norm : Setup F a b c u)
    (hw : Width w) (liveX : x ∈ live w a b c u) :
    TailRows (15*p) (Stride.restrictTo (15*p) C (phase F x)) ∧
      Covers (Stride.restrictTo (15*p) C (phase F x)) := by
  letI : NeZero (15*p) := ⟨by omega⟩
  have initial : TailRows 1 C := fun r hr =>
    ⟨(ok.1 r hr).1,(ok.1 r hr).2.1,(ok.1 r hr).2.2,Nat.coprime_one_right _⟩
  constructor
  · intro r hr
    obtain ⟨gt,od,sf,cp⟩ := restrict_tail (15*p) initial (phase F x) _ hr
    rw [Nat.one_mul] at cp
    exact ⟨gt,od,sf,cp⟩
  apply restrict_cover _ initial
  intro t
  obtain ⟨r,mem,hit⟩ := cov (phase F x + ↑(15*p : Nat)*t)
  exact ⟨r,mem,surviving hp big ok norm hw liveX mem hit,hit⟩

end OddCover.Wide
