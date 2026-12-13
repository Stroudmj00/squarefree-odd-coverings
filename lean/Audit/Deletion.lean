import Audit.Upper

/-!
Independent deletion test for the displayed construction. This rules
out deleting a row with all other rows unchanged. It does not rule
out other systems that use 7 five times.
-/
namespace OddCover
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option Elab.async false

private def witnesses : List (Row × Int) := example7.zip [
  8, 2, 17, 32, 33, 62, 7, 35, 126, 42,
  483, 189, 1785, 3150, 12600, 105, 1470, 8610, 3045, 4410,
  5985, 14280, 4830, 10395, 3675, 11970, 2520, 10815, 16380, 2730,
  6930, 5775, 31395, 17745, 21945, 20790, 23310, 210, 7140, 44100,
  9660, 31605, 8505, 30450, 0, 57750, 36960, 35805, 73920, 13860,
  12705, 50820, 32760, 181545, 121485, 61425, 1365, 196560, 136500, 30030,
  187110, 88935, 246015, 147840, 46410, 92820]

private def accepts (n : Int) (r : Row) : Bool :=
  decide ((n - (r.residue : Int)) % (r.modulus : Int) = 0)

private theorem check :
    witnesses.map Prod.fst = example7 ∧
    (witnesses.all fun t =>
      decide (example7.filter (accepts t.2) = [t.1])) = true := by
  decide +kernel

theorem example7_irredundant (r : Row) (hr : r ∈ example7) :
    ¬ Covers (example7.erase r) := by
  have nodup : example7.Nodup := by decide +kernel
  rw [← check.1] at hr
  obtain ⟨⟨s, n⟩, mem, eq⟩ := List.mem_map.mp hr
  change s = r at eq
  subst s
  have only : example7.filter (accepts n) = [r] :=
    of_decide_eq_true (List.all_eq_true.mp check.2 _ mem)
  intro covers
  obtain ⟨z, hz, hit⟩ := covers n
  have belongs : z ∈ example7.filter (accepts n) :=
    List.mem_filter.mpr ⟨List.mem_of_mem_erase hz,
      decide_eq_true (Int.emod_eq_zero_of_dvd hit)⟩
  rw [only, List.mem_singleton] at belongs
  subst z
  exact nodup.not_mem_erase hz

#print axioms OddCover.example7_irredundant
end OddCover
