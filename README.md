# Lower bounds for exceptional prime multiplicity in squarefree odd coverings

Michael Stroud • 13 December 2026 • Review draft v1

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Verification instructions](#replay) · [Original question](https://arxiv.org/pdf/2104.00602#page=2)

**How many times must 7 appear as a modulus?** Consider a finite collection of congruences covering every integer, with all moduli odd, squarefree and greater than one. Only the modulus 7 may repeat. Harrington, Sun and Wong proved that six uses suffice. This draft gives a computer-assisted argument that five uses cannot suffice.

For any odd prime $p$, let $\tau_p$ count the minimum number of occurrences of $p$ itself under the same rules. The draft proposes $\tau_7=6$ and $\tau_p\ge p-4$. Together with the stronger bounds at small primes and known constructions, this implies that dropping squarefreeness strictly lowers the minimum for every prime $p\ge5$.

**Review status.** This is an unrefereed, AI-assisted research draft. It addresses the squarefree variant in Question 1.5 of Harrington, Sun and Wong. Erdős problem #7 remains outside the scope of this result. Reports of earlier work and corrections to the argument or software are welcome in [Issues](https://github.com/Stroudmj00/squarefree-odd-coverings/issues).

## Lean verification

[Read the definitions](lean/Audit/Signed.lean) · [Inspect the theorems](lean/Audit/Review.lean) · [Reproduce the checks](lean/README.md#reproduction)

The formalization proves $\tau_7=6$ and $\tau_p\ge p-4$ for every odd prime, with the stronger lower bounds in the paper's table. The [mathematical reductions](lean/Audit/Implications.lean) and the six-use construction use only standard Lean axioms. The lower bounds also rely on Lean's native compiler and runtime for the large finite checks. The [dependency audit](lean/checks/Trust.lean) identifies the computations used for each claim.

The signed-residue formulation is proved equivalent to the internal divisibility formulation. The original Python and C++ checks remain available separately. The formalization verifies the bounds and leaves the review of novelty and the manuscript to readers.

## Contents

- [Lean 4 proofs and verification instructions](lean/README.md) cover the six-use construction, the exclusion of five or fewer uses, the uniform bound and the stronger small-prime bounds.
- paper.pdf and paper.tex contain the manuscript and its LaTeX source.
- tools/verify-repeated-prime.py checks the uniform bounds.
- tools/audit-repeated-prime.cpp checks those bounds using separate arithmetic and finite enumeration.
- tools/verify-tau-seven.py builds the price tables and tests a covering with six uses of 7.
- tools/tau-seven-masks.cpp tests the proposed obstruction to five or fewer uses.
- certificates/tau-seven contains the four integer weight files for the second calculation.
- SHA256SUMS.txt lists checksums for the package contents other than the manifest itself.

## Replay

The commands below run the original computational checks. For the separate Lean audit, see [its reproduction instructions](lean/README.md#reproduction).

Use Python 3.10 or newer and a C++17 compiler with unsigned 128-bit integers, such as GCC or Clang. No external Python packages or network access are needed. Run one command at a time from the directory containing this README. Keep the certificate directory in its original location. Assertions are required. Do not use Python `-O` or C++ `-DNDEBUG`.

To check the file hashes before running, use `sha256sum -c SHA256SUMS.txt` on Linux or `shasum -a 256 -c SHA256SUMS.txt` on macOS.

### Linux or macOS with a compatible compiler

~~~sh
build=$(mktemp -d)
python3 -B tools/verify-repeated-prime.py
g++ -O3 -std=c++17 tools/audit-repeated-prime.cpp -o "$build/uniform"
"$build/uniform"
g++ -O3 -std=c++17 tools/tau-seven-masks.cpp -o "$build/seven"
python3 -B tools/verify-tau-seven.py --bin "$build/seven" --audit
~~~

### Windows PowerShell with GCC or LLVM-MinGW

~~~powershell
$build = Join-Path $env:TEMP ([guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $build | Out-Null
python -B tools/verify-repeated-prime.py
g++ -O3 -std=c++17 tools/audit-repeated-prime.cpp -o "$build/uniform.exe"
& "$build/uniform.exe"
g++ -O3 -std=c++17 tools/tau-seven-masks.cpp -o "$build/seven.exe"
python -B tools/verify-tau-seven.py --bin "$build/seven.exe" --audit
~~~

Each command should exit successfully. The second proof checks a period of 255,255 integers for the upper bound. For the lower bound the expected counts and minimum margins in billionths are as follows.

| Grid | Single | Paired | Minimum margin |
| --- | ---: | ---: | ---: |
| 111010 | 7 | 80613 | 388954 |
| 111020 | 262 | 28208 | 45687 |
| 111021 | 382 | 26520 | 123675 |
| 011021 | 527 | 0 | 9900256 |

The replay on 13 December 2026 used Python 3.14.0 and Clang 22.1.7 on Windows. The verifier tested 1,178 single-prime and 135,341 two-prime inequalities. The `--audit` flag repeated eight selected maximizations without pruning. These checks concern the arithmetic. Independent review is particularly useful for the use of increasing differences in Part I, the transfer of prices in Section II.4 and the weighted inequality (II.3) on page 11.

To typeset the source, run `tectonic paper.tex`. A first build may download TeX resources. The compiled PDF is included.

## Context

- [Harrington, Sun and Wong (2022)](https://arxiv.org/pdf/2104.00602) pose Questions 1.4 and 1.5, give the upper bound at 7 in Theorem 3.4 and summarize unrestricted constructions in Table 1.
- [Bispels et al. (2026)](https://doi.org/10.1016/j.disc.2026.115013) improve unrestricted constructions in Theorem 2.4.
- [Dai, Li, Li and Yi (2026)](https://arxiv.org/abs/2611.15110) develop the directional convexity comparison used in the paper.

OpenAI Codex assisted with the mathematics, search for weights, code and writing. Gemini 4 Neon High reviewed the argument and code without running the checks. The manuscript gives the disclosure on page 12.
