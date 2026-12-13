import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Audit

/-! Reject missing theorems, unlisted axioms and changes in the set of native
computations that each conclusion depends on. These names are pinned to
Lean 4.29.1. A kernel replay alone does not validate a native decision. -/

open Lean Elab Command
def checkDeps (t : Name) (bases : List Name) : CommandElabM Unit := do
  unless (← getEnv).contains t do throwError "missing declaration {t}"
  let actual := (← collectAxioms t).toList
  let ordinary := [`propext, `Classical.choice, `Quot.sound]
  let extra := actual.filter fun a => !ordinary.contains a
  let expected := bases.map fun n => n ++ `_native.native_decide.ax_1_1
  unless extra.length == expected.length && expected.all (fun n => extra.contains n) do
    throwError "unexpected dependencies for {t} {extra}"
  logInfo m!"{t} uses {extra.length} named native evaluations"

set_option maxHeartbeats 2400000 in
run_cmd do
  let prices := [`OddCover.Cuts.evaluated, `OddCover.Cuts.priceEvaluated]
  let grids := [`OddCover.Search.checkedFirst, `OddCover.Search.checkedSecond,
    `OddCover.Search.checkedThird, `OddCover.Search.checkedFourth]
  let seven := prices ++ grids
  let uniform := [`OddCover.Wide.checked]
  let small := [`OddCover.Wide.smallEvaluated]
  let allEight := seven ++ uniform ++ small
  for t in allEight do checkDeps t [t]
  for t in [`OddCover.six_attained, `OddCover.Search.lower_of_checks,
      `OddCover.Wide.uniform_of_check, `SignedCover.tau_spec, `SignedCover.realized_iff,
      `SignedCover.six_suffice, `SignedCover.seven_of_checks, `SignedCover.uniform_of_check] do
    checkDeps t []
  checkDeps `OddCover.Cuts.tables [`OddCover.Cuts.evaluated]
  checkDeps `OddCover.Cuts.books prices
  checkDeps `OddCover.grid_checks grids
  for t in [`OddCover.no_five_or_fewer, `OddCover.seven_lower, `OddCover.tau_seven,
      `SignedCover.no_five_or_fewer, `SignedCover.tau_seven] do
    checkDeps t seven
  for t in [`OddCover.uniform_lower, `OddCover.all_odd_primes, `OddCover.five_lower,
      `SignedCover.uniform_lower, `SignedCover.uniform_add] do
    checkDeps t uniform
  for t in [`OddCover.eleven_lower, `OddCover.thirteen_to_twenty_three] do
    checkDeps t small
  for t in [`OddCover.headline, `SignedCover.headline] do
    checkDeps t (seven ++ uniform)
  for t in [`OddCover.paper_bounds, `SignedCover.paper_bounds] do
    checkDeps t allEight
  logInfo "All dependency sets matched."

#check SignedCover.headline
#check SignedCover.paper_bounds
#print axioms SignedCover.six_suffice
#print axioms SignedCover.no_five_or_fewer
#print axioms SignedCover.tau_seven
#print axioms SignedCover.uniform_lower
#print axioms SignedCover.paper_bounds
