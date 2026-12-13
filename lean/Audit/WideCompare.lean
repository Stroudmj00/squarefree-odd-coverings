import Audit.WideHinge

/-! Only one schedule and two benchmarks are needed to prove p − 4.
Including p as an unused prime after restriction is harmless. -/
namespace OddCover.Wide
open OddCover.Signs OddCover.Recursion OddCover.Compare OddCover.Stride

def limit (w : Nat) :=
  if w = 3 then Signs.bound 3620000 73200000 1252000000 6600000000
  else if w = 4 then Signs.bound 6500000 130000000 1692000000 8364000000
  else Signs.bound 11200000 188100000 2031000000 9500000000

theorem strict {w : Nat} (hw : Width w) (n : Nat) :
    ((bench w n).map (limit w)).sum < unit * (bench w n).length := by
  have aux (short : Bool) (e : Nat) :
      ((paddedList (chooseCase w short) e).map (limit w)).sum <
        unit * (paddedList (chooseCase w short) e).length := by
    induction e with
    | zero => rcases hw with rfl|rfl|rfl <;> cases short <;> decide +kernel
    | succ m ih =>
      have grow (c : Case) : paddedList c (m+1) = 1 :: paddedList c m := by
        simp [paddedList,List.replicate_succ]
      rw [grow,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      have : limit w 1 < unit := by rcases hw with rfl|rfl|rfl <;> decide +kernel
      omega
  exact aux _ _

def Fits (w : Nat) (V : Nat → Rat) : Prop :=
  ∀ n, n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 → (unit : Rat)*V n ≤ limit w n

variable {k j w : Nat} {ps : List Nat} {t : Nat → Nat}

theorem fits_all (hw : Width w) (s : Schedule k j ps t) {c : Case} (fits : Fits w (diagonal j t ps))
    (extra : Nat) (n : Nat) (mem : n ∈ paddedList c extra) :
    (unit : Rat)*diagonal j t ps n ≤ limit w n := by
  rcases List.mem_append.mp mem with h|h
  · have one : n = 1 := (List.eq_of_mem_replicate h)
    exact fits _ (Or.inl one)
  have opts : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 :=
    of_decide_eq_true (List.all_eq_true.mp (list_check c).2.1 n h)
  by_cases three : n = 3
  · subst n
    have mid := Fees.diagonal_midpoint s 2 (by decide)
    have mul := Rat.mul_le_mul_of_nonneg_left mid
      (show 0 ≤ (unit : Rat) from Rat.natCast_nonneg)
    have a := fits 2 (by decide)
    have b := fits 4 (by decide)
    have eq := congrArg (fun i : Nat => (i : Rat)) (show 2*limit w 3 = limit w 2 + limit w 4 by
      rcases hw with rfl|rfl|rfl <;> decide +kernel)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at eq
    change (unit : Rat)*(2*diagonal j t ps 3) ≤
      (unit : Rat)*(diagonal j t ps 2 + diagonal j t ps 4) at mul
    rw [show (unit : Rat)*(2*diagonal j t ps 3) = 2*((unit : Rat)*diagonal j t ps 3)
      by grind only,show (unit : Rat)*(diagonal j t ps 2+diagonal j t ps 4) =
        unit*diagonal j t ps 2+unit*diagonal j t ps 4 by grind only] at mul
    grind only
  exact fits _ (by omega)

theorem sum_le (L : List Nat) (V : Nat → Rat)
    (upper : ∀ n ∈ L, (unit : Rat)*V n ≤ limit w n) :
    (unit : Rat)*(L.map V).sum ≤ ((L.map (limit w)).sum : Rat) := by
  induction L with
  | nil => change (unit : Rat)*0 ≤ 0; grind only
  | cons n L ih =>
    have a := upper n List.mem_cons_self
    have b := ih (fun _ h => upper _ (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Rat.natCast_add]
    rw [show (unit : Rat)*(V n+(L.map V).sum) = unit*V n+unit*(L.map V).sum by grind only]
    grind only


theorem exclude_width {p : Nat} {C : List Row} (hw : Width w) (s : Schedule k j ps t)
    (dv : k ∣ 15*p)
    (fits : Fits w (diagonal j t ps)) (hp : IsOddPrime p) (big : 7 ≤ p)
    (ok : Allowed p C) (cov : Covers C) (few : Uses p C + w ≤ p) : False := by
  obtain ⟨F,a,b,c,u,ha,hb,hc,norm⟩ := setup hp big ok hw few
  let S := live w a b c u
  let rows := fun x => restrictTo (15*p) C (phase F x)
  have valid : ∀ R ∈ S.map rows, TailRows k R ∧ Covers R := by
    intro R h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨tail,cover⟩ := projected hp big ok cov norm hw hx
    refine ⟨?_,cover⟩
    intro r hr
    obtain ⟨gt,od,sf,cp⟩ := tail r hr
    exact ⟨gt,od,sf,Nat.Coprime.coprime_dvd_right dv cp⟩
  have len : 7*w-7 ≤ S.length := (single_mass hw ha hb hc u
    (y := ⟨0,0,0⟩) (by rcases hw with rfl|rfl|rfl <;> decide +kernel)).1
  have eq := (bench_profile hw len).1
  have major (d m : Nat) : hinge ((S.map rows).map counts) d m ≤ excess (bench w S.length) m := by
    obtain ⟨s,hs,cap⟩ := stencil hp big ok hw F d
    apply Nat.le_trans _ (dominate hw ha hb hc u s hs m)
    unfold hinge
    rw [List.map_map,List.map_map]
    exact mono (S := S) (f := fun x => Uses d (rows x) - m)
      (g := fun x => load s x - m) (fun x hx => Nat.sub_le_sub_right (cap x (belongs hw hx).1) m)
  have lower := comparison s _ valid _ (by rw [List.length_map,eq]) major
  rw [List.length_map] at lower
  have up : ∀ n ∈ bench w S.length, (unit : Rat)*diagonal j t ps n ≤ limit w n :=
    fits_all hw s (c := chooseCase w (decide (S.length = 7*w-7))) fits (S.length-(7*w-6))
  have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left lower
    (show 0 ≤ (unit : Rat) from Rat.natCast_nonneg)) (sum_le _ _ up)
  have lt := Rat.natCast_lt_natCast.mpr (strict hw S.length)
  rw [eq,Rat.natCast_mul] at lt
  exact (Rat.not_lt.mpr h) lt

theorem seven_prime : IsOddPrime 7 := by
  refine ⟨by decide,by decide,?_⟩
  have tab : ((List.range 8).all fun n => decide (n ∣ 7 → n = 1 ∨ n = 7)) = true :=
    by decide +kernel
  intro n h
  have := Nat.le_of_dvd (by decide : 0 < 7) h
  exact of_decide_eq_true (List.all_eq_true.mp tab n (List.mem_range.mpr (by omega))) h

theorem uniform_of_fits (s : Schedule 15 j ps t) (fits : Fits 5 (diagonal j t ps)) :
    UniformClaim := by
  intro p hp C ok cov
  by_cases big : 7 ≤ p
  · by_cases few : Uses p C + 5 ≤ p
    · exact (exclude_width (w := 5) (by simp [Width]) s (Nat.dvd_mul_right 15 _) fits hp big ok cov few).elim
    omega
  have := hp.2.1
  by_cases small : p ≤ 4
  · omega
  have e : p = 5 := by omega
  subst p
  by_cases used : Uses 5 C = 0
  · have miss : 5 ∉ C.map Row.modulus := List.count_eq_zero.mp used
    have eq : (C.map Row.modulus).filter (fun m => m != 5) = C.map Row.modulus := by
      apply List.filter_eq_self.mpr
      intro a mem
      exact bne_iff_ne.mpr (fun e => miss (e ▸ mem))
    have nd := ok.2
    rw [eq] at nd
    have ok7 : Allowed 7 C := ⟨ok.1,nd.sublist List.filter_sublist⟩
    have few := Low.unique_count (m := 7) ok (by decide)
    exact (exclude_width (w := 5) (by simp [Width]) s (Nat.dvd_mul_right 15 _) fits seven_prime (by decide) ok7 cov (by omega)).elim
  omega

#print axioms OddCover.Wide.uniform_of_fits
end OddCover.Wide
