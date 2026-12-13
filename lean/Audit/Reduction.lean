import Audit.Single

/-! End-to-end reduction from a hypothetical covering with at most five
uses of 7 to a covering and price obstruction on one of the four grids.
The weighted certificate and the construction of prices remain open. -/
namespace OddCover.Anchor
open OddCover.Low OddCover.Grid OddCover.Rect

/-- Each choice of windows is made before any further label or price
is selected. A single tuple A,B,C,D works across every cell and price. -/
def Obstruction (s : Layout) : Prop :=
  ∃ X ∈ Candidates s, ∃ Y ∈ Candidates s, ∃ Z ∈ Candidates s,
    ∃ R : Cell → List Row, ∃ W : ∀ c, c ∈ cells s → Window (R c) (X c) (Y c) (Z c),
      (∀ c (hc : c ∈ cells s),
        1 ≤ X c ∧ X c ≤ 8 ∧ 1 ≤ Y c ∧ Y c ≤ 8 ∧ 1 ≤ Z c ∧ Z c ≤ 8 ∧
        7 ≤ (W c hc).live.length ∧ removed (W c hc).is (W c hc).js (W c hc).cut = (Z c : Int) ∧
        (∀ i ∈ (W c hc).is, Stride.TailRows 1155 (sliceRows (R c) 11 i) ∧
          Covers (sliceRows (R c) 11 i)) ∧
        ∀ i j, (i,j) ∈ (W c hc).live →
          Stride.TailRows 15015 (suffixRows (R c) i j) ∧ Covers (suffixRows (R c) i j)) ∧
      (∀ d : Nat, ∃ A ∈ Candidates s, ∃ B ∈ Candidates s, ∃ C ∈ Candidates s, ∃ D ∈ Candidates s,
        (∀ c (hc : c ∈ cells s), ∀ f : Nat → Int, Convex f →
          (∀ i j, i ≤ j → f i ≤ f j) →
          Cost (W c hc).is (fun i => f (Uses d (sliceRows (R c) 11 i))) ≤
            (((11-X c : Nat) : Int)-1) * f (A c) + f (A c+B c)) ∧
        ∀ c (hc : c ∈ cells s), ∀ f : Nat → Int, Convex f →
          (∀ i j, i ≤ j → f i ≤ f j) → (∀ n, 1 ≤ n → 0 ≤ f n) →
          4 * price (W c hc) d f ≤ gross (11-X c) (13-Y c) f (A c) (B c) (C c) (D c))

theorem necessary_obstruction {L : List Row} (ok : Allowed 7 L) (cov : Covers L)
    (few : Uses 7 L ≤ 5) : ∃ s ∈ representatives, Obstruction s := by
  obtain ⟨s,rep,R,bd,X,hx,Y,hy,Z,hz,win⟩ := necessary_windows ok cov few
  let W := fun c hc => Classical.choose (win c hc).2.2.2.2.2.2
  refine ⟨s,rep,X,hx,Y,hy,Z,hz,R,W,?_,?_⟩
  · intro c hc
    obtain ⟨later,covered,zlo,zhi,xhi,yhi,_⟩ := win c hc
    have many : 7 ≤ (W c hc).live.length :=
      (Classical.choose_spec (win c hc).2.2.2.2.2.2).1
    exact ⟨positive_candidate hx _,xhi,positive_candidate hy _,yhi,zlo,zhi,many,
      (W c hc).cuts,fun _ hi => slice_cover prime_eleven later covered (W c hc).fi hi,
      fun _ _ live => (W c hc).cover later covered live⟩
  · intro d
    obtain ⟨A,ha,ba⟩ := bd d
    obtain ⟨B,hb,bb⟩ := bd (d*11)
    obtain ⟨C,hc,bc⟩ := bd (d*13)
    obtain ⟨D,hd,be⟩ := bd (d*143)
    refine ⟨A,ha,B,hb,C,hc,D,hd,?_,?_⟩
    · intro c mem f convex mono
      rw [← (W c mem).ni]
      exact single_price prime_eleven (W c mem).fi (W c mem).di d convex mono
        (ba c mem).1 (bb c mem).1
    intro c mem f convex mono pos
    obtain ⟨_,_,zlo,_,xhi,yhi,_⟩ := win c mem
    exact window_price (W c mem) xhi yhi zlo d convex mono pos
      (positive_candidate ha c) (ba c mem).1 (bb c mem).1 (bc c mem).1 (be c mem).1

#print axioms OddCover.Anchor.necessary_obstruction
end OddCover.Anchor
