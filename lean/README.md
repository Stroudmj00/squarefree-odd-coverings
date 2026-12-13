# Lean audit of the squarefree odd covering draft

**Partial formalization of [review-v1](https://github.com/Stroudmj00/squarefree-odd-coverings/tree/b952382f8a43957dc9b95571d8d6e9fe1500b01f).** Lean verifies the six-use construction and several parts of the lower-bound argument. The proposed exclusion of five uses and the uniform bound remain unproved in Lean. See [the remaining steps](#route-to-a-complete-lower-bound).

## What is the theorem?

[Statement.lean](Audit/Statement.lean) represents a system by a list of congruences. A row covers an integer if its modulus divides the difference from its residue. The domain includes negative integers. A modulus must be odd, greater than one and divisible by no square of an integer at least two. Removing occurrences of the exceptional modulus leaves a list of moduli with no duplicates. Counting uses of 7 includes the first occurrence. Distinct multiples such as 21 do not count toward that number.

The principal target is `OddCover.Exact 7 6`. Its two conjuncts are existence with six uses and impossibility with fewer. Lean has checked only the first conjunct. The general target is `OddCover.UniformClaim`. The additional small-prime claims must also be proved for a complete certification of all bounds in the draft. The comparison with unrestricted coverings uses separate results in the literature.

## Checked milestones

| File | Checked conclusion | Scope |
| --- | --- | --- |
| [Upper](Audit/Upper.lean) | A covering with 66 classes and exactly six uses of 7 exists. | The proof treats every integer directly using congruences and explicit divisibility witnesses. |
| [Deletion](Audit/Deletion.lean) | Removing any row from this particular list leaves an integer uncovered. | Changing the other rows remains possible. |
| [Grid](Audit/Grid.lean) | All 128 normalized layouts contain a relabeled copy of one of four templates. | Digit swaps, permutations, distinct images and containment are checked. |
| [Select](Audit/Select.lean) and [LowGrid](Audit/LowGrid.lean) | Every hypothetical cover using 7 at most five times forces one of the four templates. | Includes fewer than five uses, missing rows, repeated residues and arbitrary finite lists of moduli. |
| [Stride](Audit/Stride.lean) and [Projection](Audit/Projection.lean) | Restricting to a surviving progression of positive stride q gives another covering of all integers. Each new modulus is the old modulus divided by its gcd with q. | The proof preserves oddness, squarefreeness and coprimality with the eliminated factors. It is used at 105 and 143. |
| [Masks](Audit/Masks.lean) and [Relabel](Audit/Relabel.lean) | Every surviving projected modulus has at most eight contributing original moduli. Interchanging the two binary axes permutes the eight masks. | The row for each possible original modulus fixes a common digit tuple across cells. |
| [Patterns](Audit/Patterns.lean) and [Prune](Audit/Prune.lean) | For each label a single maximal count vector dominates its counts in all cells. Discarding dominated partial sums preserves that property. | The Lean enumerator has a soundness and completeness proof up to equality on the grid. The original C++ program is outside the proof. |
| [Window](Audit/Window.lean) | For common candidates X, Y, Z, select exactly 11−X and 13−Y digits and remove exactly Z pairs in every cell. | Repeated hits cause no problem. At least seven points survive in each cell. |
| [Charges](Audit/Charges.lean) and [Pricing](Audit/Pricing.lean) | Each surviving point has a covering with moduli coprime to 15015. For each later label the four types of contributions obey the rectangle price bound. | Applies to integer prices that are increasing, discretely convex and nonnegative at positive arguments. |
| [Single](Audit/Single.lean) | At any odd prime the slices over free digits are covers. Their row counts give the single-line price bound. | At 11 this supplies the geometric estimate for (II.4) on the same digits used for the two-prime bound. |
| [Prepend](Audit/Prepend.lean) | The rational step in (I.2) is necessary for actual coverings if the suffix price is necessary, nonnegative, monotone and has increasing differences. | Labels at most one or divisible by the current prime are excluded from the two suffix vectors. The proof of preservation is in Preserve. |
| [Reduction](Audit/Reduction.lean) | Any hypothetical five-use covering implies `OddCover.Anchor.Obstruction` on one of the four grids. | The derivation starts from the statement over the integers. Proving that every such obstruction is impossible remains open in Lean. |
| [PrimeStep](Audit/PrimeStep.lean) | The free-digit calculation and necessity of the threshold formula (I.2). | Assumes a monotone cost with increasing differences, coverage on free digits and the capacity inequalities. |
| [Tail](Audit/Tail.lean) | A rational cubic bound, its diagonal update, a product bound for a block and a backward estimate between blocks. | These estimates feed into the finite tail construction. |
| [Path](Audit/Path.lean) | Clipping a common path gives the required cost upper bound when increments are increasing. | Used in the hinge comparison and the construction of independent prices. |
| [Rectangle](Audit/Rectangle.lean) | The single-line compression bound and the rectangular upper bound through deletion and the four-term convexity inequality in II.5. | This holds for a nondecreasing discretely convex integer price on natural arguments. The weighted sum over labels, grids and rays remains. |
| [Slope](Audit/Slope.lean), [Blend](Audit/Blend.lean) and [Preserve](Audit/Preserve.lean) | The threshold step preserves nonnegativity, monotonicity, increasing differences and necessity. | The pure-coordinate step uses exact finite differences, including the change of branch. |
| [Finite](Audit/Finite.lean), [Cubic](Audit/Cubic.lean) and [Diagonal](Audit/Diagonal.lean) | Build a necessary cubic cost on finite prime lists and compute its exact diagonal. | This proof uses finite recursion in place of the probability argument in the paper. |
| [PrimeCount](Audit/PrimeCount.lean), [Block](Audit/Block.lean) and [TailBound](Audit/TailBound.lean) | For n = 2^j, at most 2n/j primes lie in (n, 2n]. For j ≥ 20 the tail coefficient is at most 3/n². | Includes the binomial estimate, all dyadic intervals, and the extra nonnegative term making the diagonal exact. |
| [Hinge](Audit/Hinge.lean), [Rounds](Audit/Rounds.lean) and [Majorize](Audit/Majorize.lean) | Derive the cost comparison from the hinge inequalities (I.3). | The proof charges a common path by coordinate and avoids a separate sorting argument. |
| [Support](Audit/Support.lean) and [Comparison](Audit/Comparison.lean) | (I.3) implies (I.4) for every finite family of projected coverings and any valid prime schedule. | The proof constructs its own finite support, with no fixed upper bound on the row moduli. |
| [Fees](Audit/Fees.lean) and [Independent](Audit/Independent.lean) | Prove (II.2) before interpolation, with one convex price per label, and the midpoint comparison for the diagonal. | Prices are shared across all coverings up to an arbitrary common bound. |
| [Intervals](Audit/Intervals.lean), [Coefficients](Audit/Coefficients.lean) and [Table](Audit/Table.lean) | Prove both rounding directions and a finite table algorithm for any mesh closed under required doublings. | This validates the recurrence. Computing the paper's full prime schedules in the kernel is still outstanding. |
| [TableCheck](Audit/TableCheck.lean) | A three-prime test at 3 and 12, plus a negative control with a missing doubling partner. | This is a regression test on a short list. |
| [Signs](Audit/Signs.lean) | All seven Part I lists have the required hinge values and strict signs at the printed endpoint bounds, even after padding with ones. | `exclude` requires proofs of the four endpoint bounds and of the applicable grid hypotheses. |

## Reading the reduction

Start with [necessary_obstruction](Audit/Reduction.lean). For each grid, X, Y, Z and all the selected windows are fixed before the remaining label d or the price function is chosen. The four vectors A, B, C, D for d, 11d, 13d and 143d are then chosen once for the entire grid. The same A and B work in the single-prime estimate, with the same digits selected at 11. One may vary the price among cells without changing those vectors. The function `gross` is four times the relaxed bound in Section II.5 of the paper, with the deletion coefficient weakened using Z ≥ 1. The returned coverings may still have arbitrarily many primes in their moduli.

## Reproduction

The Lean project uses Lean 4.29.1 and its standard library. Install that version with Lake and `leanchecker` available on your command path. The optional Python check below requires NumPy.

Run the following in PowerShell from the local repository root.

~~~powershell
.\lean\verify.ps1
~~~

With Lean 4.29.1 available on another machine, run these commands from this directory.

~~~sh
lake build Audit
lake env leanchecker -v Audit
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) requests the axiom reports. The PowerShell script checks that each reported set is a subset of `propext`, `Classical.choice` and `Quot.sound`. On 13 December 2026 the build, the replay of 44 modules and the 94 named axiom checks passed. The replay uses Lean's own kernel. For independent review of a final claim, also use a separate specification and the [Lean validation guidance](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## Optional check of the four counts

Running each of the four Lean expressions in [checks/Counts.lean](checks/Counts.lean) with one thread reproduced the draft's counts. These are evaluations of the proved enumeration algorithm. The numerical equalities are outside the kernel proof. To reproduce from this directory, run `lake env lean -j1 -M 1000 checks/Counts.lean` after building.

| Grid | 111010 | 111020 | 111021 | 011021 |
| --- | ---: | ---: | ---: | ---: |
| Maximal vectors | 407 | 344 | 442 | 527 |

## Numerical challenge independent of Lean

[checks/tight.py](checks/tight.py) does not import the original programs or use their tables. It uses Python 3 with NumPy and reads the published weight file. Run `python -B checks/tight.py` from this directory. The program rebuilds the diagonal at scale 10^29, recomputes transfer increments by evaluating endpoint differences, constructs all 4,626 distinct full sums on grid 111020 and retains 344 maximal vectors. It computes the two maxima below directly without midpoint pruning.

| Test | X | Y | Cut | Signed excess after scaling | Margin in billionths, rounded down |
| --- | --- | --- | ---: | ---: | ---: |
| Single (II.4) | 4455233 | — | 3 | −51,169,607,400 | 45,687 |
| Paired (II.3) | 3375223 | 2824242 | 5 | −107,948,393,291,848 | 21,125,062 |

The original computation identified these inputs as attaining the smallest reported margins in their respective tests on this grid. The independent program rechecks those two inputs. It does not prove that the margins are minimal. The first input requires 79 × 344² = 9,348,544 scores. As a control, a looser estimate allowing the midpoint terms to maximize separately gives a positive upper bound for the same weights. It fails to certify the contradiction. All conclusions from this script are outside the Lean proof.

## Route to a complete lower bound

1. For Part I, derive the hinge hypotheses for the two-by-two grid and the variable-width three-dimensional grids from the original rows. Justify the omitted-prime comparison or certify the individual schedules directly. The final table signs are checked independently in Signs.
2. Validate each prime list and threshold schedule, including omissions. Evaluate the intervals for the actual cutoffs 2^22 and 2^20, and prove that the endpoints imply the numerical hypotheses. The short numerical test does not certify a longer schedule.
3. For Part II, transfer the independent prices from the suffix through the remaining primes. Prove interpolation on the mesh, decomposition into nonnegative multiples of hinges, the transfer increments, slope rounding and the extension beyond the endpoints. Combine the prices with the geometric bounds and justify the weighted sums in (II.3) and (II.4).
4. Prove a checker for the numerical witnesses. Verify simultaneous symmetry, coverage of the grids and weight choices, and the pruning used to bound price maxima. Certify the actual 136,519 inequalities. Existing Python and C++ checks are separate from kernel verification.
5. Derive `OddCover.LowerBound 7 6` and combine it with `OddCover.six_attained` to get `OddCover.Exact 7 6`. Close the uniform and stronger small-prime results. Rebuild in a clean environment, inspect final axiom reports and have a reader compare the definitions with [Harrington, Sun and Wong, Question 1.5](https://arxiv.org/pdf/2104.00602#page=2).

**Scope.** OpenAI Codex assisted with this formalization and its tests. A successful build verifies the included statements under their listed hypotheses. The full paper still requires mathematical review and further formalization.
