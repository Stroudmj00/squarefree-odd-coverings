# Lean proof of the squarefree multiplicity bounds

[Review the definitions](Audit/Signed.lean) · [Read the conclusions](Audit/Review.lean) · [See the finite obligations](Audit/Implications.lean) · [Reproduce the checks](#reproduction)

This project formalizes the main claims and the stronger lower bounds in [Michael Stroud's review draft](../paper.pdf). The question is [Harrington, Sun and Wong, Question 1.5](https://arxiv.org/pdf/2104.00602#page=2). The manuscript is unrefereed.

| Claim | Lean declaration | Native computations |
| --- | --- | ---: |
| Six uses of 7 suffice | [`SignedCover.six_suffice`](Audit/Translation.lean) | 0 |
| Five or fewer uses are impossible | [`SignedCover.no_five_or_fewer`](Audit/Review.lean) | 6 |
| $\tau_7=6$ | [`SignedCover.tau_seven`](Audit/Review.lean) | 6 |
| $\tau_p\ge p-4$ for every odd prime | [`SignedCover.uniform_lower`](Audit/Review.lean) | 1 |
| All four claims together | [`SignedCover.headline`](Audit/Review.lean) | 7 |
| All bounds in the proposed theorem, including $p=5,11,13,17,19,23$ | [`SignedCover.paper_bounds`](Audit/Review.lean) | 8 |

These counts refer to distinct computations. The six for the lower bound at 7 are reused in the exact result. **The lower bounds use Lean's `native_decide` and depend on the compiler and runtime.** The upper bound and the proofs that the finite checks imply the bounds use only the standard Lean axioms. See [trust and review](#trust-and-review) below.

## What is minimized?

A system is a finite list of pairs $(m,a)$ with a natural modulus and an integer residue. Every integer must have the same remainder as at least one listed residue modulo its modulus. All moduli are odd, squarefree and greater than one. Each modulus other than $p$ occurs at most once. We count all entries with modulus exactly $p$, including the first. For example, a class modulo 21 contributes nothing to the count at 7.

- [Signed](Audit/Signed.lean) states these rules without importing the implementation. [Minimum](Audit/Minimum.lean) constructs a cover using all $p$ classes modulo $p$ and proves that a least count exists. The fallback in `tau` is unreachable for every odd prime.
- [Statement](Audit/Statement.lean) uses divisibility of differences, natural residue representatives and a no-duplicates test after deleting $p$. [Translation](Audit/Translation.lean) proves both descriptions realize exactly the same counts. It also proves equivalence of the two definitions of primality and of the minimum and lower-bound statements.
- [Main](Audit/Main.lean) and [TableResults](Audit/TableResults.lean) give the internal theorems. [Review](Audit/Review.lean) translates them back to the signed formulation. The equivalent inequality $p\le\tau_p+4$ is included to make the meaning at $p=3$ explicit.

## Reproduction

Use a **fresh checkout of the entire repository** so the four text files under [certificates/tau-seven](../certificates/tau-seven) are available at their original relative paths. The pinned distribution is Lean 4.29.1 with Lake, its bundled toolchain and `leanchecker`. No Mathlib, external solver, Python program or C++ verifier is needed for the proof. Use a short checkout path if your Windows installation imposes path-length limits.

From the repository root in PowerShell, run

~~~powershell
.\lean\verify.ps1
~~~

On other systems, run these commands from `lean/`. The PowerShell script also checks every standard-axiom report in `Audit.lean` against an allowlist.

~~~sh
export LEAN_NUM_THREADS=1
unset LEAN_PATH
lake build Audit
lake env leanchecker -v Audit Weighted
lake env lean -j1 -M 1450 Audit.lean
lake env lean -j1 -M 1450 checks/Trust.lean
~~~

The checks are CPU intensive. Allow tens of minutes for a fresh build. The first grid can be quiet for many minutes. Subsequent builds can reuse the results in `.lake/`. To repeat the computations from scratch, use a new source checkout. The optional diagnostic `lake env lean -j1 -M 1000 checks/Cases.lean` counts the cases without repeating the weighted maximizations.

## Trust and review

There are two parts to verification.

1. **Mathematical implications.** [Implications](Audit/Implications.lean) gives the precise six closed Boolean equations sufficient for $\tau_7=6$ and the one sufficient for the uniform bound. It imports none of the native decisions. [Audit.lean](Audit.lean) requests 294 axiom reports for the construction, translations and reductions. [verify.ps1](verify.ps1) rejects an axiom outside `propext`, `Classical.choice` and `Quot.sound` in these reports.
2. **Finite evaluations.** The declarations in the next table use `native_decide`. In Lean 4.29.1 each introduces a named native dependency. [Trust.lean](checks/Trust.lean) collects the transitive axioms and rejects missing or additional native dependencies, placeholders and unexpected axioms in the final theorems. It prints the principal types and axiom reports. Kernel replay checks the proof terms. Rebuilding from source runs the native computations again. Neither procedure independently verifies the compiler.

| File | Closed computation |
| --- | --- |
| [Uniform](Audit/Uniform.lean) | The common prime schedule and four endpoints for the uniform inequality and the stronger bound at 5. |
| [CutEvaluation](Audit/CutEvaluation.lean) | The suffix interval computations for all five sets of interpolation points. |
| [PriceEvaluation](Audit/PriceEvaluation.lean) | Five price constructions, their transfers, convexity and final rounding checks. |
| [First](Audit/SearchFirst.lean), [Second](Audit/SearchSecond.lean), [Third](Audit/SearchThird.lean), [Fourth](Audit/SearchFourth.lean) | One complete coefficient and weight search check on each canonical grid. |
| [SmallEvaluation](Audit/SmallEvaluation.lean) | Five additional schedules for the stronger claims at 11, 13, 17, 19 and 23. |

The formalization proves the stated bounds. It uses a different derivation in places. It does not audit every line of prose, establish novelty, verify the cited unrestricted constructions or settle the unrestricted odd covering problem. Independent mathematical review is welcome.

## How the proof works

**The construction.** [Upper](Audit/Upper.lean) verifies a 66-row covering with exactly six uses of 7 by explicit divisibility arguments on arbitrary integers. [Deletion](Audit/Deletion.lean) proves this particular list is irredundant. Irredundancy by itself would say nothing about other lists.

**The common estimate.** [Prepend](Audit/Prepend.lean), [Preserve](Audit/Preserve.lean) and [Finite](Audit/Finite.lean) build a necessary cost for a finite list of primes. [PrimeCount](Audit/PrimeCount.lean) and [TailBound](Audit/TailBound.lean) handle the tail by a binomial estimate on dyadic blocks. [Comparison](Audit/Comparison.lean) proves the hinge comparison, including construction of a support large enough for each actual collection of coverings. [Sieve](Audit/Sieve.lean) proves that the computed prime schedules contain exactly the required primes up to the cutoff. [Table](Audit/Table.lean) verifies the interval recurrence. In particular, the cutoff is independent of the size of the moduli in a covering.

For the uniform result, [WideRows](Audit/WideRows.lean) and [WideMasks](Audit/WideMasks.lean) restrict a hypothetical covering to surviving digits at 3, 5 and $p$. [WideHinge](Audit/WideHinge.lean) bounds the excess of the projected counts above every integer threshold. [WideCompare](Audit/WideCompare.lean) excludes coverings with at most $p-5$ occurrences for $p\ge 7$. [WideEndpoints](Audit/WideEndpoints.lean) uses one schedule through $2^{20}$ and a proved tail estimate. The manuscript's Part I calculation uses $2^{22}$. The shorter schedule suffices for these inequalities. The other table entries use [Five](Audit/Five.lean) and [SmallPrimes](Audit/SmallPrimes.lean).

**The sharper bound at 7.** The argument starts with any cover using 7 at most five times. There is no restriction on its length or on the number of prime factors.

1. [Grid](Audit/Grid.lean) and [Select](Audit/Select.lean) reduce the 128 normalized layouts to four representatives. [Prune](Audit/Prune.lean) generates the maximal placement count vectors and proves that they dominate every possible placement. The argument permits missing rows and repeated residues.
2. [Window](Audit/Window.lean) chooses the free digits at 11 and 13. [Pricing](Audit/Pricing.lean) and [Single](Audit/Single.lean) bound charges for a common choice of placements. [Frames](Audit/Frames.lean) combines these bounds. In particular, the same vector for $d$ occurs in the two mixed terms involving $11d$ and $13d$. This is the shared-placement condition in (II.3).
3. [Independent](Audit/Independent.lean), [Chords](Audit/Chords.lean) and [StartingLaw](Audit/StartingLaw.lean) turn the suffix cost into convex prices. [Knots](Audit/Knots.lean) supplies proposed interval endpoints, checked by [CutCheck](Audit/CutCheck.lean). [Transfer](Audit/Transfer.lean), [Carry](Audit/Carry.lean) and [CertifiedBook](Audit/CertifiedBook.lean) verify the transfer through the earlier primes for all permitted counts.
4. [Weighted](Weighted.lean) computes maxima with unbounded natural numbers. [WeightedBounds](Audit/WeightedBounds.lean) proves the validity of the pruning rules. [Revenue](Audit/Revenue.lean) keeps the shared placement when bounding both mixed terms. [WeightedSums](Audit/WeightedSums.lean) and [ExcludeFrame](Audit/ExcludeFrame.lean) prove that a strict inequality excludes the frame.
5. [Search](Audit/Search.lean) reads the four weight files as proposed witnesses. The checker generates its own profiles. A missing required record or failed inequality makes the check fail. [Orientation](Audit/Orientation.lean) proves the simultaneous symmetry used on the first grid. [Exclusion](Audit/Exclusion.lean) combines all of the steps and rules out every cover with at most five occurrences, given the finite checks.

| Grid | Maximal profiles | Single tests | Paired tests |
| --- | ---: | ---: | ---: |
| 111010 | 407 | 7 | 80,613 |
| 111020 | 344 | 262 | 28,208 |
| 111021 | 442 | 382 | 26,520 |
| 011021 | 527 | 527 | 0 |
| Total | 1,720 | 1,178 | 135,341 |

The totals give 136,519 strict inequalities. [Cases.lean](checks/Cases.lean) checks these branch counts. [Counts.lean](checks/Counts.lean) only computes the profile counts. Neither diagnostic is an assumption of the theorems.

## Numerical challenge independent of Lean

[checks/tight.py](checks/tight.py) does not import the original programs or use their tables. It uses Python 3 with NumPy and reads the published weight file. Run `python -B checks/tight.py` from this directory. The program rebuilds the diagonal at scale 10^29, recomputes transfer increments by evaluating endpoint differences, constructs all 4,626 distinct full sums on grid 111020 and retains 344 maximal vectors. It computes the two maxima below directly without midpoint pruning.

| Test | X | Y | Cut | Signed excess after scaling | Margin in billionths, rounded down |
| --- | --- | --- | ---: | ---: | ---: |
| Single (II.4) | 4455233 | — | 3 | −51,169,607,400 | 45,687 |
| Paired (II.3) | 3375223 | 2824242 | 5 | −107,948,393,291,848 | 21,125,062 |

The original computation identified these inputs as attaining the smallest reported margins in their respective tests on this grid. The independent program rechecks those two inputs. It does not prove that the margins are minimal. The first input requires 79 × 344² = 9,348,544 scores. As a control, a looser estimate allowing the midpoint terms to maximize separately gives a positive upper bound for the same weights. It fails to certify the contradiction. All conclusions from this script are outside the Lean proof.

OpenAI Codex assisted with this formalization, the tests and the documentation.
