import Audit.Statement

/-!
An explicit covering with 66 congruences, including exactly six of modulus 7.
Each row carries a linear divisibility witness in the proof below. No scan of
integers in a period and no external search result are used as hypotheses.
-/
namespace OddCover
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

def example7 : List Row := [
  ⟨7, 1⟩, ⟨7, 2⟩, ⟨7, 3⟩, ⟨7, 4⟩, ⟨7, 5⟩,
  ⟨7, 6⟩, ⟨3, 1⟩, ⟨21, 14⟩, ⟨5, 1⟩, ⟨15, 12⟩,
  ⟨35, 28⟩, ⟨105, 84⟩, ⟨11, 3⟩, ⟨33, 15⟩, ⟨55, 5⟩,
  ⟨77, 28⟩, ⟨165, 150⟩, ⟨231, 63⟩, ⟨385, 350⟩, ⟨1155, 945⟩,
  ⟨13, 5⟩, ⟨39, 6⟩, ⟨65, 20⟩, ⟨91, 21⟩, ⟨195, 165⟩,
  ⟨273, 231⟩, ⟨455, 245⟩, ⟨1365, 1260⟩, ⟨17, 9⟩, ⟨51, 27⟩,
  ⟨85, 45⟩, ⟨119, 63⟩, ⟨255, 30⟩, ⟨357, 252⟩, ⟨595, 525⟩,
  ⟨1785, 1155⟩, ⟨143, 1⟩, ⟨429, 210⟩, ⟨715, 705⟩, ⟨1001, 56⟩,
  ⟨2145, 1080⟩, ⟨3003, 1575⟩, ⟨5005, 3500⟩, ⟨15015, 420⟩, ⟨187, 0⟩,
  ⟨561, 528⟩, ⟨935, 495⟩, ⟨1309, 462⟩, ⟨2805, 990⟩, ⟨3927, 2079⟩,
  ⟨6545, 6160⟩, ⟨19635, 11550⟩, ⟨221, 52⟩, ⟨663, 546⟩, ⟨1105, 1040⟩,
  ⟨1547, 1092⟩, ⟨3315, 1365⟩, ⟨4641, 1638⟩, ⟨7735, 5005⟩, ⟨23205, 6825⟩,
  ⟨2431, 2354⟩, ⟨7293, 1419⟩, ⟨12155, 2915⟩, ⟨17017, 11704⟩, ⟨36465, 9945⟩,
  ⟨51051, 41769⟩]

private theorem period_squarefree : Squarefree 255255 := by
  have tab : ((List.range 506).all fun d => d < 2 || 255255 % (d * d) != 0) = true :=
    by decide +kernel
  intro d hd hdv
  have le := Nat.le_of_dvd (by decide : 0 < 255255) hdv
  have small : d < 506 := by
    apply Classical.byContradiction
    intro h
    have b : 506 ≤ d := by omega
    have := Nat.mul_le_mul b b
    omega
  have test := List.all_eq_true.mp tab d (List.mem_range.mpr small)
  simp [Nat.mod_eq_zero_of_dvd hdv, Nat.not_lt_of_ge hd] at test

theorem example7_allowed : Allowed 7 example7 := by
  have tab : (example7.all fun r =>
      decide (1 < r.modulus ∧ r.modulus % 2 = 1 ∧ r.modulus ∣ 255255)) = true :=
    by decide +kernel
  constructor
  · intro r hr
    obtain ⟨gt, odd, divides⟩ := of_decide_eq_true (List.all_eq_true.mp tab r hr)
    exact ⟨gt, odd, fun d hd h => period_squarefree d hd (Nat.dvd_trans h divides)⟩
  · decide +kernel

theorem example7_counts : example7.length = 66 ∧ Uses 7 example7 = 6 := by
  decide +kernel

private def Miss (n : Int) : Prop := ∀ r ∈ example7, ¬ Hits n r

-- For each digit pattern, Bézout coefficients give a witness for
-- n - residue = modulus * quotient, even for negative n.
private theorem clash0 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 1) : False := by
  apply miss ⟨7, 1⟩ (by decide +kernel)
  refine ⟨(1) * (n / 7) + (0), ?_⟩
  change n - 1 = 7 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  calc
    _ = 7 * ((1) * (n / 7) + (0))
        + (-1) * (1 + 7 * (n / 7) - n) := by grind only
    _ = _ := by rw [e7]; simp

private theorem clash1 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 2) : False := by
  apply miss ⟨7, 2⟩ (by decide +kernel)
  refine ⟨(1) * (n / 7) + (0), ?_⟩
  change n - 2 = 7 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  calc
    _ = 7 * ((1) * (n / 7) + (0))
        + (-1) * (2 + 7 * (n / 7) - n) := by grind only
    _ = _ := by rw [e7]; simp

private theorem clash2 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 3) : False := by
  apply miss ⟨7, 3⟩ (by decide +kernel)
  refine ⟨(1) * (n / 7) + (0), ?_⟩
  change n - 3 = 7 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  calc
    _ = 7 * ((1) * (n / 7) + (0))
        + (-1) * (3 + 7 * (n / 7) - n) := by grind only
    _ = _ := by rw [e7]; simp

private theorem clash3 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 4) : False := by
  apply miss ⟨7, 4⟩ (by decide +kernel)
  refine ⟨(1) * (n / 7) + (0), ?_⟩
  change n - 4 = 7 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  calc
    _ = 7 * ((1) * (n / 7) + (0))
        + (-1) * (4 + 7 * (n / 7) - n) := by grind only
    _ = _ := by rw [e7]; simp

private theorem clash4 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 5) : False := by
  apply miss ⟨7, 5⟩ (by decide +kernel)
  refine ⟨(1) * (n / 7) + (0), ?_⟩
  change n - 5 = 7 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  calc
    _ = 7 * ((1) * (n / 7) + (0))
        + (-1) * (5 + 7 * (n / 7) - n) := by grind only
    _ = _ := by rw [e7]; simp

private theorem clash5 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 6) : False := by
  apply miss ⟨7, 6⟩ (by decide +kernel)
  refine ⟨(1) * (n / 7) + (0), ?_⟩
  change n - 6 = 7 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  calc
    _ = 7 * ((1) * (n / 7) + (0))
        + (-1) * (6 + 7 * (n / 7) - n) := by grind only
    _ = _ := by rw [e7]; simp

private theorem clash6 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 1) : False := by
  apply miss ⟨3, 1⟩ (by decide +kernel)
  refine ⟨(1) * (n / 3) + (0), ?_⟩
  change n - 1 = 3 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  calc
    _ = 3 * ((1) * (n / 3) + (0))
        + (-1) * (1 + 3 * (n / 3) - n) := by grind only
    _ = _ := by rw [e3]; simp

private theorem clash7 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h3 : n % 3 = 2) : False := by
  apply miss ⟨21, 14⟩ (by decide +kernel)
  refine ⟨(-2) * (n / 7) + (1) * (n / 3) + (0), ?_⟩
  change n - 14 = 21 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  calc
    _ = 21 * ((-2) * (n / 7) + (1) * (n / 3) + (0))
        + (6) * (0 + 7 * (n / 7) - n)
        + (-7) * (2 + 3 * (n / 3) - n) := by grind only
    _ = _ := by rw [e7, e3]; simp

private theorem clash8 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 1) : False := by
  apply miss ⟨5, 1⟩ (by decide +kernel)
  refine ⟨(1) * (n / 5) + (0), ?_⟩
  change n - 1 = 5 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  calc
    _ = 5 * ((1) * (n / 5) + (0))
        + (-1) * (1 + 5 * (n / 5) - n) := by grind only
    _ = _ := by rw [e5]; simp

private theorem clash9 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 2) : False := by
  apply miss ⟨15, 12⟩ (by decide +kernel)
  refine ⟨(-1) * (n / 3) + (2) * (n / 5) + (0), ?_⟩
  change n - 12 = 15 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  calc
    _ = 15 * ((-1) * (n / 3) + (2) * (n / 5) + (0))
        + (5) * (0 + 3 * (n / 3) - n)
        + (-6) * (2 + 5 * (n / 5) - n) := by grind only
    _ = _ := by rw [e3, e5]; simp

private theorem clash10 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h5 : n % 5 = 3) : False := by
  apply miss ⟨35, 28⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 7) + (3) * (n / 5) + (1), ?_⟩
  change n - 28 = 35 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  calc
    _ = 35 * ((-4) * (n / 7) + (3) * (n / 5) + (1))
        + (20) * (0 + 7 * (n / 7) - n)
        + (-21) * (3 + 5 * (n / 5) - n) := by grind only
    _ = _ := by rw [e7, e5]; simp

private theorem clash11 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h7 : n % 7 = 0) (h5 : n % 5 = 4) : False := by
  apply miss ⟨105, 84⟩ (by decide +kernel)
  refine ⟨(-1) * (n / 3) + (1) * (n / 7) + (1) * (n / 5) + (0), ?_⟩
  change n - 84 = 105 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  calc
    _ = 105 * ((-1) * (n / 3) + (1) * (n / 7) + (1) * (n / 5) + (0))
        + (35) * (0 + 3 * (n / 3) - n)
        + (-15) * (0 + 7 * (n / 7) - n)
        + (-21) * (4 + 5 * (n / 5) - n) := by grind only
    _ = _ := by rw [e3, e7, e5]; simp

private theorem clash12 {n : Int} (miss : Miss n)
    (h11 : n % 11 = 3) : False := by
  apply miss ⟨11, 3⟩ (by decide +kernel)
  refine ⟨(1) * (n / 11) + (0), ?_⟩
  change n - 3 = 11 * _
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  calc
    _ = 11 * ((1) * (n / 11) + (0))
        + (-1) * (3 + 11 * (n / 11) - n) := by grind only
    _ = _ := by rw [e11]; simp

private theorem clash13 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h11 : n % 11 = 4) : False := by
  apply miss ⟨33, 15⟩ (by decide +kernel)
  refine ⟨(-1) * (n / 3) + (4) * (n / 11) + (1), ?_⟩
  change n - 15 = 33 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  calc
    _ = 33 * ((-1) * (n / 3) + (4) * (n / 11) + (1))
        + (11) * (0 + 3 * (n / 3) - n)
        + (-12) * (4 + 11 * (n / 11) - n) := by grind only
    _ = _ := by rw [e3, e11]; simp

private theorem clash14 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h11 : n % 11 = 5) : False := by
  apply miss ⟨55, 5⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 5) + (9) * (n / 11) + (4), ?_⟩
  change n - 5 = 55 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  calc
    _ = 55 * ((-4) * (n / 5) + (9) * (n / 11) + (4))
        + (44) * (0 + 5 * (n / 5) - n)
        + (-45) * (5 + 11 * (n / 11) - n) := by grind only
    _ = _ := by rw [e5, e11]; simp

private theorem clash15 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h11 : n % 11 = 6) : False := by
  apply miss ⟨77, 28⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 7) + (8) * (n / 11) + (4), ?_⟩
  change n - 28 = 77 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  calc
    _ = 77 * ((-5) * (n / 7) + (8) * (n / 11) + (4))
        + (55) * (0 + 7 * (n / 7) - n)
        + (-56) * (6 + 11 * (n / 11) - n) := by grind only
    _ = _ := by rw [e7, e11]; simp

private theorem clash16 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h11 : n % 11 = 7) : False := by
  apply miss ⟨165, 150⟩ (by decide +kernel)
  refine ⟨(-2) * (n / 3) + (2) * (n / 5) + (3) * (n / 11) + (1), ?_⟩
  change n - 150 = 165 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  calc
    _ = 165 * ((-2) * (n / 3) + (2) * (n / 5) + (3) * (n / 11) + (1))
        + (110) * (0 + 3 * (n / 3) - n)
        + (-66) * (0 + 5 * (n / 5) - n)
        + (-45) * (7 + 11 * (n / 11) - n) := by grind only
    _ = _ := by rw [e3, e5, e11]; simp

private theorem clash17 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 8) : False := by
  apply miss ⟨231, 63⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (3) * (n / 7) + (10) * (n / 11) + (7), ?_⟩
  change n - 63 = 231 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  calc
    _ = 231 * ((-4) * (n / 3) + (3) * (n / 7) + (10) * (n / 11) + (7))
        + (308) * (0 + 3 * (n / 3) - n)
        + (-99) * (0 + 7 * (n / 7) - n)
        + (-210) * (8 + 11 * (n / 11) - n) := by grind only
    _ = _ := by rw [e3, e7, e11]; simp

private theorem clash18 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 9) : False := by
  apply miss ⟨385, 350⟩ (by decide +kernel)
  refine ⟨(-7) * (n / 5) + (6) * (n / 7) + (6) * (n / 11) + (4), ?_⟩
  change n - 350 = 385 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  calc
    _ = 385 * ((-7) * (n / 5) + (6) * (n / 7) + (6) * (n / 11) + (4))
        + (539) * (0 + 5 * (n / 5) - n)
        + (-330) * (0 + 7 * (n / 7) - n)
        + (-210) * (9 + 11 * (n / 11) - n) := by grind only
    _ = _ := by rw [e5, e7, e11]; simp

private theorem clash19 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 10) : False := by
  apply miss ⟨1155, 945⟩ (by decide +kernel)
  refine ⟨(-2) * (n / 3) + (1) * (n / 5) + (2) * (n / 7) + (2) * (n / 11) + (1), ?_⟩
  change n - 945 = 1155 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  calc
    _ = 1155 * ((-2) * (n / 3) + (1) * (n / 5) + (2) * (n / 7) + (2) * (n / 11) + (1))
        + (770) * (0 + 3 * (n / 3) - n)
        + (-231) * (0 + 5 * (n / 5) - n)
        + (-330) * (0 + 7 * (n / 7) - n)
        + (-210) * (10 + 11 * (n / 11) - n) := by grind only
    _ = _ := by rw [e3, e5, e7, e11]; simp

private theorem clash20 {n : Int} (miss : Miss n)
    (h13 : n % 13 = 5) : False := by
  apply miss ⟨13, 5⟩ (by decide +kernel)
  refine ⟨(1) * (n / 13) + (0), ?_⟩
  change n - 5 = 13 * _
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 13 * ((1) * (n / 13) + (0))
        + (-1) * (5 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e13]; simp

private theorem clash21 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h13 : n % 13 = 6) : False := by
  apply miss ⟨39, 6⟩ (by decide +kernel)
  refine ⟨(-2) * (n / 3) + (9) * (n / 13) + (4), ?_⟩
  change n - 6 = 39 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 39 * ((-2) * (n / 3) + (9) * (n / 13) + (4))
        + (26) * (0 + 3 * (n / 3) - n)
        + (-27) * (6 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e3, e13]; simp

private theorem clash22 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h13 : n % 13 = 7) : False := by
  apply miss ⟨65, 20⟩ (by decide +kernel)
  refine ⟨(-3) * (n / 5) + (8) * (n / 13) + (4), ?_⟩
  change n - 20 = 65 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 65 * ((-3) * (n / 5) + (8) * (n / 13) + (4))
        + (39) * (0 + 5 * (n / 5) - n)
        + (-40) * (7 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e5, e13]; simp

private theorem clash23 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h13 : n % 13 = 8) : False := by
  apply miss ⟨91, 21⟩ (by decide +kernel)
  refine ⟨(-1) * (n / 7) + (2) * (n / 13) + (1), ?_⟩
  change n - 21 = 91 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 91 * ((-1) * (n / 7) + (2) * (n / 13) + (1))
        + (13) * (0 + 7 * (n / 7) - n)
        + (-14) * (8 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e7, e13]; simp

private theorem clash24 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h13 : n % 13 = 9) : False := by
  apply miss ⟨195, 165⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (4) * (n / 5) + (7) * (n / 13) + (4), ?_⟩
  change n - 165 = 195 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 195 * ((-4) * (n / 3) + (4) * (n / 5) + (7) * (n / 13) + (4))
        + (260) * (0 + 3 * (n / 3) - n)
        + (-156) * (0 + 5 * (n / 5) - n)
        + (-105) * (9 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e3, e5, e13]; simp

private theorem clash25 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h7 : n % 7 = 0) (h13 : n % 13 = 10) : False := by
  apply miss ⟨273, 231⟩ (by decide +kernel)
  refine ⟨(-2) * (n / 3) + (2) * (n / 7) + (5) * (n / 13) + (3), ?_⟩
  change n - 231 = 273 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 273 * ((-2) * (n / 3) + (2) * (n / 7) + (5) * (n / 13) + (3))
        + (182) * (0 + 3 * (n / 3) - n)
        + (-78) * (0 + 7 * (n / 7) - n)
        + (-105) * (10 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e3, e7, e13]; simp

private theorem clash26 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h13 : n % 13 = 11) : False := by
  apply miss ⟨455, 245⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 5) + (4) * (n / 7) + (3) * (n / 13) + (2), ?_⟩
  change n - 245 = 455 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 455 * ((-4) * (n / 5) + (4) * (n / 7) + (3) * (n / 13) + (2))
        + (364) * (0 + 5 * (n / 5) - n)
        + (-260) * (0 + 7 * (n / 7) - n)
        + (-105) * (11 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e5, e7, e13]; simp

private theorem clash27 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h13 : n % 13 = 12) : False := by
  apply miss ⟨1365, 1260⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (2) * (n / 5) + (6) * (n / 7) + (1) * (n / 13) + (0), ?_⟩
  change n - 1260 = 1365 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 1365 * ((-4) * (n / 3) + (2) * (n / 5) + (6) * (n / 7) + (1) * (n / 13) + (0))
        + (1820) * (0 + 3 * (n / 3) - n)
        + (-546) * (0 + 5 * (n / 5) - n)
        + (-1170) * (0 + 7 * (n / 7) - n)
        + (-105) * (12 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e3, e5, e7, e13]; simp

private theorem clash28 {n : Int} (miss : Miss n)
    (h17 : n % 17 = 9) : False := by
  apply miss ⟨17, 9⟩ (by decide +kernel)
  refine ⟨(1) * (n / 17) + (0), ?_⟩
  change n - 9 = 17 * _
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 17 * ((1) * (n / 17) + (0))
        + (-1) * (9 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e17]; simp

private theorem clash29 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h17 : n % 17 = 10) : False := by
  apply miss ⟨51, 27⟩ (by decide +kernel)
  refine ⟨(-1) * (n / 3) + (6) * (n / 17) + (3), ?_⟩
  change n - 27 = 51 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 51 * ((-1) * (n / 3) + (6) * (n / 17) + (3))
        + (17) * (0 + 3 * (n / 3) - n)
        + (-18) * (10 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e17]; simp

private theorem clash30 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h17 : n % 17 = 11) : False := by
  apply miss ⟨85, 45⟩ (by decide +kernel)
  refine ⟨(-2) * (n / 5) + (7) * (n / 17) + (4), ?_⟩
  change n - 45 = 85 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 85 * ((-2) * (n / 5) + (7) * (n / 17) + (4))
        + (34) * (0 + 5 * (n / 5) - n)
        + (-35) * (11 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e5, e17]; simp

private theorem clash31 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h17 : n % 17 = 12) : False := by
  apply miss ⟨119, 63⟩ (by decide +kernel)
  refine ⟨(-2) * (n / 7) + (5) * (n / 17) + (3), ?_⟩
  change n - 63 = 119 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 119 * ((-2) * (n / 7) + (5) * (n / 17) + (3))
        + (34) * (0 + 7 * (n / 7) - n)
        + (-35) * (12 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e7, e17]; simp

private theorem clash32 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h17 : n % 17 = 13) : False := by
  apply miss ⟨255, 30⟩ (by decide +kernel)
  refine ⟨(-2) * (n / 3) + (1) * (n / 5) + (8) * (n / 17) + (6), ?_⟩
  change n - 30 = 255 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 255 * ((-2) * (n / 3) + (1) * (n / 5) + (8) * (n / 17) + (6))
        + (170) * (0 + 3 * (n / 3) - n)
        + (-51) * (0 + 5 * (n / 5) - n)
        + (-120) * (13 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e5, e17]; simp

private theorem clash33 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h7 : n % 7 = 0) (h17 : n % 17 = 14) : False := by
  apply miss ⟨357, 252⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (4) * (n / 7) + (13) * (n / 17) + (10), ?_⟩
  change n - 252 = 357 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 357 * ((-4) * (n / 3) + (4) * (n / 7) + (13) * (n / 17) + (10))
        + (476) * (0 + 3 * (n / 3) - n)
        + (-204) * (0 + 7 * (n / 7) - n)
        + (-273) * (14 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e7, e17]; simp

private theorem clash34 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h17 : n % 17 = 15) : False := by
  apply miss ⟨595, 525⟩ (by decide +kernel)
  refine ⟨(-1) * (n / 5) + (1) * (n / 7) + (1) * (n / 17) + (0), ?_⟩
  change n - 525 = 595 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 595 * ((-1) * (n / 5) + (1) * (n / 7) + (1) * (n / 17) + (0))
        + (119) * (0 + 5 * (n / 5) - n)
        + (-85) * (0 + 7 * (n / 7) - n)
        + (-35) * (15 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e5, e7, e17]; simp

private theorem clash35 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h17 : n % 17 = 16) : False := by
  apply miss ⟨1785, 1155⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 3) + (3) * (n / 5) + (5) * (n / 7) + (6) * (n / 17) + (5), ?_⟩
  change n - 1155 = 1785 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 1785 * ((-5) * (n / 3) + (3) * (n / 5) + (5) * (n / 7) + (6) * (n / 17) + (5))
        + (2975) * (0 + 3 * (n / 3) - n)
        + (-1071) * (0 + 5 * (n / 5) - n)
        + (-1275) * (0 + 7 * (n / 7) - n)
        + (-630) * (16 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e5, e7, e17]; simp

private theorem clash36 {n : Int} (miss : Miss n)
    (h11 : n % 11 = 1) (h13 : n % 13 = 1) : False := by
  apply miss ⟨143, 1⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 11) + (6) * (n / 13) + (0), ?_⟩
  change n - 1 = 143 * _
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 143 * ((-5) * (n / 11) + (6) * (n / 13) + (0))
        + (65) * (1 + 11 * (n / 11) - n)
        + (-66) * (1 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e11, e13]; simp

private theorem clash37 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h11 : n % 11 = 1) (h13 : n % 13 = 2) : False := by
  apply miss ⟨429, 210⟩ (by decide +kernel)
  refine ⟨(-1) * (n / 3) + (2) * (n / 11) + (2) * (n / 13) + (0), ?_⟩
  change n - 210 = 429 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 429 * ((-1) * (n / 3) + (2) * (n / 11) + (2) * (n / 13) + (0))
        + (143) * (0 + 3 * (n / 3) - n)
        + (-78) * (1 + 11 * (n / 11) - n)
        + (-66) * (2 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e3, e11, e13]; simp

private theorem clash38 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h11 : n % 11 = 1) (h13 : n % 13 = 3) : False := by
  apply miss ⟨715, 705⟩ (by decide +kernel)
  refine ⟨(-8) * (n / 5) + (10) * (n / 11) + (9) * (n / 13) + (2), ?_⟩
  change n - 705 = 715 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 715 * ((-8) * (n / 5) + (10) * (n / 11) + (9) * (n / 13) + (2))
        + (1144) * (0 + 5 * (n / 5) - n)
        + (-650) * (1 + 11 * (n / 11) - n)
        + (-495) * (3 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e5, e11, e13]; simp

private theorem clash39 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h11 : n % 11 = 1) (h13 : n % 13 = 4) : False := by
  apply miss ⟨1001, 56⟩ (by decide +kernel)
  refine ⟨(-9) * (n / 7) + (4) * (n / 11) + (12) * (n / 13) + (4), ?_⟩
  change n - 56 = 1001 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 1001 * ((-9) * (n / 7) + (4) * (n / 11) + (12) * (n / 13) + (4))
        + (1287) * (0 + 7 * (n / 7) - n)
        + (-364) * (1 + 11 * (n / 11) - n)
        + (-924) * (4 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e7, e11, e13]; simp

private theorem clash40 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h11 : n % 11 = 2) (h13 : n % 13 = 1) : False := by
  apply miss ⟨2145, 1080⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 3) + (4) * (n / 5) + (7) * (n / 11) + (3) * (n / 13) + (1), ?_⟩
  change n - 1080 = 2145 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 2145 * ((-5) * (n / 3) + (4) * (n / 5) + (7) * (n / 11) + (3) * (n / 13) + (1))
        + (3575) * (0 + 3 * (n / 3) - n)
        + (-1716) * (0 + 5 * (n / 5) - n)
        + (-1365) * (2 + 11 * (n / 11) - n)
        + (-495) * (1 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e3, e5, e11, e13]; simp

private theorem clash41 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 2) (h13 : n % 13 = 2) : False := by
  apply miss ⟨3003, 1575⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (4) * (n / 7) + (5) * (n / 11) + (4) * (n / 13) + (1), ?_⟩
  change n - 1575 = 3003 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 3003 * ((-4) * (n / 3) + (4) * (n / 7) + (5) * (n / 11) + (4) * (n / 13) + (1))
        + (4004) * (0 + 3 * (n / 3) - n)
        + (-1716) * (0 + 7 * (n / 7) - n)
        + (-1365) * (2 + 11 * (n / 11) - n)
        + (-924) * (2 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e3, e7, e11, e13]; simp

private theorem clash42 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 2) (h13 : n % 13 = 3) : False := by
  apply miss ⟨5005, 3500⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 5) + (1) * (n / 7) + (3) * (n / 11) + (5) * (n / 13) + (1), ?_⟩
  change n - 3500 = 5005 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 5005 * ((-4) * (n / 5) + (1) * (n / 7) + (3) * (n / 11) + (5) * (n / 13) + (1))
        + (4004) * (0 + 5 * (n / 5) - n)
        + (-715) * (0 + 7 * (n / 7) - n)
        + (-1365) * (2 + 11 * (n / 11) - n)
        + (-1925) * (3 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e5, e7, e11, e13]; simp

private theorem clash43 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 2) (h13 : n % 13 = 4) : False := by
  apply miss ⟨15015, 420⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 3) + (2) * (n / 5) + (5) * (n / 7) + (1) * (n / 11) + (6) * (n / 13) + (2), ?_⟩
  change n - 420 = 15015 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  calc
    _ = 15015 * ((-5) * (n / 3) + (2) * (n / 5) + (5) * (n / 7) + (1) * (n / 11) + (6) * (n / 13) + (2))
        + (25025) * (0 + 3 * (n / 3) - n)
        + (-6006) * (0 + 5 * (n / 5) - n)
        + (-10725) * (0 + 7 * (n / 7) - n)
        + (-1365) * (2 + 11 * (n / 11) - n)
        + (-6930) * (4 + 13 * (n / 13) - n) := by grind only
    _ = _ := by rw [e3, e5, e7, e11, e13]; simp

private theorem clash44 {n : Int} (miss : Miss n)
    (h11 : n % 11 = 0) (h17 : n % 17 = 0) : False := by
  apply miss ⟨187, 0⟩ (by decide +kernel)
  refine ⟨(-9) * (n / 11) + (14) * (n / 17) + (0), ?_⟩
  change n - 0 = 187 * _
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 187 * ((-9) * (n / 11) + (14) * (n / 17) + (0))
        + (153) * (0 + 11 * (n / 11) - n)
        + (-154) * (0 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e11, e17]; simp

private theorem clash45 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h11 : n % 11 = 0) (h17 : n % 17 = 1) : False := by
  apply miss ⟨561, 528⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 3) + (8) * (n / 11) + (16) * (n / 17) + (0), ?_⟩
  change n - 528 = 561 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 561 * ((-5) * (n / 3) + (8) * (n / 11) + (16) * (n / 17) + (0))
        + (935) * (0 + 3 * (n / 3) - n)
        + (-408) * (0 + 11 * (n / 11) - n)
        + (-528) * (1 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e11, e17]; simp

private theorem clash46 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h11 : n % 11 = 0) (h17 : n % 17 = 2) : False := by
  apply miss ⟨935, 495⟩ (by decide +kernel)
  refine ⟨(-7) * (n / 5) + (7) * (n / 11) + (13) * (n / 17) + (1), ?_⟩
  change n - 495 = 935 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 935 * ((-7) * (n / 5) + (7) * (n / 11) + (13) * (n / 17) + (1))
        + (1309) * (0 + 5 * (n / 5) - n)
        + (-595) * (0 + 11 * (n / 11) - n)
        + (-715) * (2 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e5, e11, e17]; simp

private theorem clash47 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h11 : n % 11 = 0) (h17 : n % 17 = 3) : False := by
  apply miss ⟨1309, 462⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 7) + (5) * (n / 11) + (2) * (n / 17) + (0), ?_⟩
  change n - 462 = 1309 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 1309 * ((-4) * (n / 7) + (5) * (n / 11) + (2) * (n / 17) + (0))
        + (748) * (0 + 7 * (n / 7) - n)
        + (-595) * (0 + 11 * (n / 11) - n)
        + (-154) * (3 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e7, e11, e17]; simp

private theorem clash48 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h11 : n % 11 = 0) (h17 : n % 17 = 4) : False := by
  apply miss ⟨2805, 990⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (1) * (n / 5) + (6) * (n / 11) + (10) * (n / 17) + (2), ?_⟩
  change n - 990 = 2805 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 2805 * ((-4) * (n / 3) + (1) * (n / 5) + (6) * (n / 11) + (10) * (n / 17) + (2))
        + (3740) * (0 + 3 * (n / 3) - n)
        + (-561) * (0 + 5 * (n / 5) - n)
        + (-1530) * (0 + 11 * (n / 11) - n)
        + (-1650) * (4 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e5, e11, e17]; simp

private theorem clash49 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 0) (h17 : n % 17 = 5) : False := by
  apply miss ⟨3927, 2079⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 3) + (1) * (n / 7) + (9) * (n / 11) + (12) * (n / 17) + (3), ?_⟩
  change n - 2079 = 3927 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 3927 * ((-5) * (n / 3) + (1) * (n / 7) + (9) * (n / 11) + (12) * (n / 17) + (3))
        + (6545) * (0 + 3 * (n / 3) - n)
        + (-561) * (0 + 7 * (n / 7) - n)
        + (-3213) * (0 + 11 * (n / 11) - n)
        + (-2772) * (5 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e7, e11, e17]; simp

private theorem clash50 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 0) (h17 : n % 17 = 6) : False := by
  apply miss ⟨6545, 6160⟩ (by decide +kernel)
  refine ⟨(-6) * (n / 5) + (2) * (n / 7) + (1) * (n / 11) + (14) * (n / 17) + (4), ?_⟩
  change n - 6160 = 6545 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 6545 * ((-6) * (n / 5) + (2) * (n / 7) + (1) * (n / 11) + (14) * (n / 17) + (4))
        + (7854) * (0 + 5 * (n / 5) - n)
        + (-1870) * (0 + 7 * (n / 7) - n)
        + (-595) * (0 + 11 * (n / 11) - n)
        + (-5390) * (6 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e5, e7, e11, e17]; simp

private theorem clash51 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 0) (h17 : n % 17 = 7) : False := by
  apply miss ⟨19635, 11550⟩ (by decide +kernel)
  refine ⟨(-7) * (n / 3) + (3) * (n / 5) + (3) * (n / 7) + (4) * (n / 11) + (16) * (n / 17) + (6), ?_⟩
  change n - 11550 = 19635 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 19635 * ((-7) * (n / 3) + (3) * (n / 5) + (3) * (n / 7) + (4) * (n / 11) + (16) * (n / 17) + (6))
        + (45815) * (0 + 3 * (n / 3) - n)
        + (-11781) * (0 + 5 * (n / 5) - n)
        + (-8415) * (0 + 7 * (n / 7) - n)
        + (-7140) * (0 + 11 * (n / 11) - n)
        + (-18480) * (7 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e5, e7, e11, e17]; simp

private theorem clash52 {n : Int} (miss : Miss n)
    (h13 : n % 13 = 0) (h17 : n % 17 = 1) : False := by
  apply miss ⟨221, 52⟩ (by decide +kernel)
  refine ⟨(-3) * (n / 13) + (4) * (n / 17) + (0), ?_⟩
  change n - 52 = 221 * _
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 221 * ((-3) * (n / 13) + (4) * (n / 17) + (0))
        + (51) * (0 + 13 * (n / 13) - n)
        + (-52) * (1 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e13, e17]; simp

private theorem clash53 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h13 : n % 13 = 0) (h17 : n % 17 = 2) : False := by
  apply miss ⟨663, 546⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (12) * (n / 13) + (7) * (n / 17) + (0), ?_⟩
  change n - 546 = 663 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 663 * ((-4) * (n / 3) + (12) * (n / 13) + (7) * (n / 17) + (0))
        + (884) * (0 + 3 * (n / 3) - n)
        + (-612) * (0 + 13 * (n / 13) - n)
        + (-273) * (2 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e13, e17]; simp

private theorem clash54 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h13 : n % 13 = 0) (h17 : n % 17 = 3) : False := by
  apply miss ⟨1105, 1040⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 5) + (2) * (n / 13) + (11) * (n / 17) + (1), ?_⟩
  change n - 1040 = 1105 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 1105 * ((-4) * (n / 5) + (2) * (n / 13) + (11) * (n / 17) + (1))
        + (884) * (0 + 5 * (n / 5) - n)
        + (-170) * (0 + 13 * (n / 13) - n)
        + (-715) * (3 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e5, e13, e17]; simp

private theorem clash55 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h13 : n % 13 = 0) (h17 : n % 17 = 4) : False := by
  apply miss ⟨1547, 1092⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 7) + (7) * (n / 13) + (3) * (n / 17) + (0), ?_⟩
  change n - 1092 = 1547 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 1547 * ((-5) * (n / 7) + (7) * (n / 13) + (3) * (n / 17) + (0))
        + (1105) * (0 + 7 * (n / 7) - n)
        + (-833) * (0 + 13 * (n / 13) - n)
        + (-273) * (4 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e7, e13, e17]; simp

private theorem clash56 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h13 : n % 13 = 0) (h17 : n % 17 = 5) : False := by
  apply miss ⟨3315, 1365⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 3) + (2) * (n / 5) + (5) * (n / 13) + (15) * (n / 17) + (4), ?_⟩
  change n - 1365 = 3315 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 3315 * ((-5) * (n / 3) + (2) * (n / 5) + (5) * (n / 13) + (15) * (n / 17) + (4))
        + (5525) * (0 + 3 * (n / 3) - n)
        + (-1326) * (0 + 5 * (n / 5) - n)
        + (-1275) * (0 + 13 * (n / 13) - n)
        + (-2925) * (5 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e5, e13, e17]; simp

private theorem clash57 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h7 : n % 7 = 0) (h13 : n % 13 = 0) (h17 : n % 17 = 6) : False := by
  apply miss ⟨4641, 1638⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (3) * (n / 7) + (11) * (n / 13) + (1) * (n / 17) + (0), ?_⟩
  change n - 1638 = 4641 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 4641 * ((-4) * (n / 3) + (3) * (n / 7) + (11) * (n / 13) + (1) * (n / 17) + (0))
        + (6188) * (0 + 3 * (n / 3) - n)
        + (-1989) * (0 + 7 * (n / 7) - n)
        + (-3927) * (0 + 13 * (n / 13) - n)
        + (-273) * (6 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e7, e13, e17]; simp

private theorem clash58 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h13 : n % 13 = 0) (h17 : n % 17 = 7) : False := by
  apply miss ⟨7735, 5005⟩ (by decide +kernel)
  refine ⟨(-7) * (n / 5) + (6) * (n / 7) + (4) * (n / 13) + (4) * (n / 17) + (1), ?_⟩
  change n - 5005 = 7735 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 7735 * ((-7) * (n / 5) + (6) * (n / 7) + (4) * (n / 13) + (4) * (n / 17) + (1))
        + (10829) * (0 + 5 * (n / 5) - n)
        + (-6630) * (0 + 7 * (n / 7) - n)
        + (-2380) * (0 + 13 * (n / 13) - n)
        + (-1820) * (7 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e5, e7, e13, e17]; simp

private theorem clash59 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h7 : n % 7 = 0) (h13 : n % 13 = 0) (h17 : n % 17 = 8) : False := by
  apply miss ⟨23205, 6825⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 3) + (1) * (n / 5) + (2) * (n / 7) + (10) * (n / 13) + (7) * (n / 17) + (3), ?_⟩
  change n - 6825 = 23205 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 23205 * ((-5) * (n / 3) + (1) * (n / 5) + (2) * (n / 7) + (10) * (n / 13) + (7) * (n / 17) + (3))
        + (38675) * (0 + 3 * (n / 3) - n)
        + (-4641) * (0 + 5 * (n / 5) - n)
        + (-6630) * (0 + 7 * (n / 7) - n)
        + (-17850) * (0 + 13 * (n / 13) - n)
        + (-9555) * (8 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e5, e7, e13, e17]; simp

private theorem clash60 {n : Int} (miss : Miss n)
    (h11 : n % 11 = 0) (h13 : n % 13 = 1) (h17 : n % 17 = 8) : False := by
  apply miss ⟨2431, 2354⟩ (by decide +kernel)
  refine ⟨(-10) * (n / 11) + (8) * (n / 13) + (5) * (n / 17) + (2), ?_⟩
  change n - 2354 = 2431 * _
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 2431 * ((-10) * (n / 11) + (8) * (n / 13) + (5) * (n / 17) + (2))
        + (2210) * (0 + 11 * (n / 11) - n)
        + (-1496) * (1 + 13 * (n / 13) - n)
        + (-715) * (8 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e11, e13, e17]; simp

private theorem clash61 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h11 : n % 11 = 0) (h13 : n % 13 = 2) (h17 : n % 17 = 8) : False := by
  apply miss ⟨7293, 1419⟩ (by decide +kernel)
  refine ⟨(-5) * (n / 3) + (4) * (n / 11) + (7) * (n / 13) + (13) * (n / 17) + (7), ?_⟩
  change n - 1419 = 7293 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 7293 * ((-5) * (n / 3) + (4) * (n / 11) + (7) * (n / 13) + (13) * (n / 17) + (7))
        + (12155) * (0 + 3 * (n / 3) - n)
        + (-2652) * (0 + 11 * (n / 11) - n)
        + (-3927) * (2 + 13 * (n / 13) - n)
        + (-5577) * (8 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e11, e13, e17]; simp

private theorem clash62 {n : Int} (miss : Miss n)
    (h5 : n % 5 = 0) (h11 : n % 11 = 0) (h13 : n % 13 = 3) (h17 : n % 17 = 8) : False := by
  apply miss ⟨12155, 2915⟩ (by decide +kernel)
  refine ⟨(-9) * (n / 5) + (9) * (n / 11) + (12) * (n / 13) + (1) * (n / 17) + (3), ?_⟩
  change n - 2915 = 12155 * _
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 12155 * ((-9) * (n / 5) + (9) * (n / 11) + (12) * (n / 13) + (1) * (n / 17) + (3))
        + (21879) * (0 + 5 * (n / 5) - n)
        + (-9945) * (0 + 11 * (n / 11) - n)
        + (-11220) * (3 + 13 * (n / 13) - n)
        + (-715) * (8 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e5, e11, e13, e17]; simp

private theorem clash63 {n : Int} (miss : Miss n)
    (h7 : n % 7 = 0) (h11 : n % 11 = 0) (h13 : n % 13 = 4) (h17 : n % 17 = 8) : False := by
  apply miss ⟨17017, 11704⟩ (by decide +kernel)
  refine ⟨(-10) * (n / 7) + (8) * (n / 11) + (3) * (n / 13) + (8) * (n / 17) + (4), ?_⟩
  change n - 11704 = 17017 * _
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 17017 * ((-10) * (n / 7) + (8) * (n / 11) + (3) * (n / 13) + (8) * (n / 17) + (4))
        + (24310) * (0 + 7 * (n / 7) - n)
        + (-12376) * (0 + 11 * (n / 11) - n)
        + (-3927) * (4 + 13 * (n / 13) - n)
        + (-8008) * (8 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e7, e11, e13, e17]; simp

private theorem clash64 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h5 : n % 5 = 0) (h11 : n % 11 = 1) (h13 : n % 13 = 0) (h17 : n % 17 = 0) : False := by
  apply miss ⟨36465, 9945⟩ (by decide +kernel)
  refine ⟨(-4) * (n / 3) + (2) * (n / 5) + (3) * (n / 11) + (4) * (n / 13) + (6) * (n / 17) + (0), ?_⟩
  change n - 9945 = 36465 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e5 := Int.emod_add_mul_ediv n 5
  rw [h5] at e5
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 36465 * ((-4) * (n / 3) + (2) * (n / 5) + (3) * (n / 11) + (4) * (n / 13) + (6) * (n / 17) + (0))
        + (48620) * (0 + 3 * (n / 3) - n)
        + (-14586) * (0 + 5 * (n / 5) - n)
        + (-9945) * (1 + 11 * (n / 11) - n)
        + (-11220) * (0 + 13 * (n / 13) - n)
        + (-12870) * (0 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e5, e11, e13, e17]; simp

private theorem clash65 {n : Int} (miss : Miss n)
    (h3 : n % 3 = 0) (h7 : n % 7 = 0) (h11 : n % 11 = 2) (h13 : n % 13 = 0) (h17 : n % 17 = 0) : False := by
  apply miss ⟨51051, 41769⟩ (by decide +kernel)
  refine ⟨(-8) * (n / 3) + (6) * (n / 7) + (10) * (n / 11) + (1) * (n / 13) + (14) * (n / 17) + (1), ?_⟩
  change n - 41769 = 51051 * _
  have e3 := Int.emod_add_mul_ediv n 3
  rw [h3] at e3
  have e7 := Int.emod_add_mul_ediv n 7
  rw [h7] at e7
  have e11 := Int.emod_add_mul_ediv n 11
  rw [h11] at e11
  have e13 := Int.emod_add_mul_ediv n 13
  rw [h13] at e13
  have e17 := Int.emod_add_mul_ediv n 17
  rw [h17] at e17
  calc
    _ = 51051 * ((-8) * (n / 3) + (6) * (n / 7) + (10) * (n / 11) + (1) * (n / 13) + (14) * (n / 17) + (1))
        + (136136) * (0 + 3 * (n / 3) - n)
        + (-43758) * (0 + 7 * (n / 7) - n)
        + (-46410) * (2 + 11 * (n / 11) - n)
        + (-3927) * (0 + 13 * (n / 13) - n)
        + (-42042) * (0 + 17 * (n / 17) - n) := by grind only
    _ = _ := by rw [e3, e7, e11, e13, e17]; simp

private theorem digits7 (x : Int) (lo : 0 ≤ x) (hi : x < 7) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega

private theorem digits3 (x : Int) (lo : 0 ≤ x) (hi : x < 3) :
    x = 0 ∨ x = 1 ∨ x = 2 := by omega

private theorem digits5 (x : Int) (lo : 0 ≤ x) (hi : x < 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega

private theorem digits11 (x : Int) (lo : 0 ≤ x) (hi : x < 11) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by omega

private theorem digits13 (x : Int) (lo : 0 ≤ x) (hi : x < 13) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by omega

private theorem digits17 (x : Int) (lo : 0 ≤ x) (hi : x < 17) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 := by omega

theorem example7_covers : Covers example7 := by
  intro n
  apply Classical.byContradiction
  intro hn
  have miss : Miss n := fun r hr h => hn ⟨r, hr, h⟩
  have h7 : n % 7 = 0 := by
    have all := digits7 (n % 7) (Int.emod_nonneg n (by decide)) (Int.emod_lt_of_pos n (by decide))
    rcases all with v | v | v | v | v | v | v
    · exact v
    · exact False.elim (clash0 miss v)
    · exact False.elim (clash1 miss v)
    · exact False.elim (clash2 miss v)
    · exact False.elim (clash3 miss v)
    · exact False.elim (clash4 miss v)
    · exact False.elim (clash5 miss v)
  have h3 : n % 3 = 0 := by
    have all := digits3 (n % 3) (Int.emod_nonneg n (by decide)) (Int.emod_lt_of_pos n (by decide))
    rcases all with v | v | v
    · exact v
    · exact False.elim (clash6 miss v)
    · exact False.elim (clash7 miss h7 v)
  have h5 : n % 5 = 0 := by
    have all := digits5 (n % 5) (Int.emod_nonneg n (by decide)) (Int.emod_lt_of_pos n (by decide))
    rcases all with v | v | v | v | v
    · exact v
    · exact False.elim (clash8 miss v)
    · exact False.elim (clash9 miss h3 v)
    · exact False.elim (clash10 miss h7 v)
    · exact False.elim (clash11 miss h3 h7 v)
  have ri : n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 2 := by
    have all := digits11 (n % 11) (Int.emod_nonneg n (by decide)) (Int.emod_lt_of_pos n (by decide))
    rcases all with v | v | v | v | v | v | v | v | v | v | v
    · exact (Or.inl v)
    · exact (Or.inr (Or.inl v))
    · exact (Or.inr (Or.inr v))
    · exact False.elim (clash12 miss v)
    · exact False.elim (clash13 miss h3 v)
    · exact False.elim (clash14 miss h5 v)
    · exact False.elim (clash15 miss h7 v)
    · exact False.elim (clash16 miss h3 h5 v)
    · exact False.elim (clash17 miss h3 h7 v)
    · exact False.elim (clash18 miss h5 h7 v)
    · exact False.elim (clash19 miss h3 h5 h7 v)
  have rj : n % 13 = 0 ∨ n % 13 = 1 ∨ n % 13 = 2 ∨ n % 13 = 3 ∨ n % 13 = 4 := by
    have all := digits13 (n % 13) (Int.emod_nonneg n (by decide)) (Int.emod_lt_of_pos n (by decide))
    rcases all with v | v | v | v | v | v | v | v | v | v | v | v | v
    · exact (Or.inl v)
    · exact (Or.inr (Or.inl v))
    · exact (Or.inr (Or.inr (Or.inl v)))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl v))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr v))))
    · exact False.elim (clash20 miss v)
    · exact False.elim (clash21 miss h3 v)
    · exact False.elim (clash22 miss h5 v)
    · exact False.elim (clash23 miss h7 v)
    · exact False.elim (clash24 miss h3 h5 v)
    · exact False.elim (clash25 miss h3 h7 v)
    · exact False.elim (clash26 miss h5 h7 v)
    · exact False.elim (clash27 miss h3 h5 h7 v)
  have rk : n % 17 = 0 ∨ n % 17 = 1 ∨ n % 17 = 2 ∨ n % 17 = 3 ∨ n % 17 = 4 ∨ n % 17 = 5 ∨ n % 17 = 6 ∨ n % 17 = 7 ∨ n % 17 = 8 := by
    have all := digits17 (n % 17) (Int.emod_nonneg n (by decide)) (Int.emod_lt_of_pos n (by decide))
    rcases all with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
    · exact (Or.inl v)
    · exact (Or.inr (Or.inl v))
    · exact (Or.inr (Or.inr (Or.inl v)))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl v))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr v))))))))
    · exact False.elim (clash28 miss v)
    · exact False.elim (clash29 miss h3 v)
    · exact False.elim (clash30 miss h5 v)
    · exact False.elim (clash31 miss h7 v)
    · exact False.elim (clash32 miss h3 h5 v)
    · exact False.elim (clash33 miss h3 h7 v)
    · exact False.elim (clash34 miss h5 h7 v)
    · exact False.elim (clash35 miss h3 h5 h7 v)
  have ij : n % 11 = 0 ∨ n % 13 = 0 := by
    rcases ri with i | i | i
    · exact Or.inl i
    · rcases rj with j | j | j | j | j
      · exact Or.inr j
      · exact False.elim (clash36 miss i j)
      · exact False.elim (clash37 miss h3 i j)
      · exact False.elim (clash38 miss h5 i j)
      · exact False.elim (clash39 miss h7 i j)
    · rcases rj with j | j | j | j | j
      · exact Or.inr j
      · exact False.elim (clash40 miss h3 h5 i j)
      · exact False.elim (clash41 miss h3 h7 i j)
      · exact False.elim (clash42 miss h5 h7 i j)
      · exact False.elim (clash43 miss h3 h5 h7 i j)
  have ik : n % 11 = 0 → n % 17 = 8 := by
    intro i
    rcases rk with k | k | k | k | k | k | k | k | k
    · exact False.elim (clash44 miss i k)
    · exact False.elim (clash45 miss h3 i k)
    · exact False.elim (clash46 miss h5 i k)
    · exact False.elim (clash47 miss h7 i k)
    · exact False.elim (clash48 miss h3 h5 i k)
    · exact False.elim (clash49 miss h3 h7 i k)
    · exact False.elim (clash50 miss h5 h7 i k)
    · exact False.elim (clash51 miss h3 h5 h7 i k)
    · exact k
  have jk : n % 13 = 0 → n % 17 = 0 := by
    intro j
    rcases rk with k | k | k | k | k | k | k | k | k
    · exact k
    · exact False.elim (clash52 miss j k)
    · exact False.elim (clash53 miss h3 j k)
    · exact False.elim (clash54 miss h5 j k)
    · exact False.elim (clash55 miss h7 j k)
    · exact False.elim (clash56 miss h3 h5 j k)
    · exact False.elim (clash57 miss h3 h7 j k)
    · exact False.elim (clash58 miss h5 h7 j k)
    · exact False.elim (clash59 miss h3 h5 h7 j k)
  rcases ij with i | j
  · have k := ik i
    rcases rj with j | j | j | j | j
    · exact (by decide : (8:Int) ≠ 0) (k.symm.trans (jk j))
    · exact clash60 miss i j k
    · exact clash61 miss h3 i j k
    · exact clash62 miss h5 i j k
    · exact clash63 miss h7 i j k
  · have k := jk j
    rcases ri with i | i | i
    · exact (by decide : (8:Int) ≠ 0) ((ik i).symm.trans k)
    · exact clash64 miss h3 h5 i j k
    · exact clash65 miss h3 h7 i j k

theorem six_attained : Attained 7 6 :=
  ⟨example7, example7_allowed, example7_covers, example7_counts.2⟩

#print axioms OddCover.six_attained
end OddCover
