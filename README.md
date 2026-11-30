# Every positive integer occurs exactly once in Quet’s triangle

**Result.** We prove the permutation conjecture that Neil J. A. Sloane posed on April 22, 2005, for a triangle introduced by Leroy Quet. We also prove that every prime from 5 onward occurs in the row immediately after its double. The original problem, its earlier numerical evidence, and David Wasserman’s observation about a related triangle are credited below. [OEIS A101513](https://oeis.org/A101513) · [Proof in ordinary mathematics](ARGUMENT.md) · [Lean proof](Proof.lean) · [Prime timing](PrimeTiming.lean)

The triangle starts with 1 in the first row and 2 and 3 in the second. To fill row $n$, take the $n$ smallest unused positive integers that share a prime factor with something in the preceding row.

| Row | Entries |
|---:|---|
| 3 | 4, 6, 8 |
| 4 | 9, 10, 12, 14 |
| 5 | 5, 7, 15, 16, 18 |
| 6 | 20, 21, 22, 24, 25, 26 |
| 7 | 11, 13, 27, 28, 30, 32, 33 |

Why does 13 wait until row 7? As a prime, it needs a multiple of 13 in the previous row. Its first opportunity comes when 26 appears. The harder part is showing that every composite, including every doubled prime, eventually arrives. The proof identifies a block of consecutive composites in each row, then shows that its range is wide enough to contain a multiple of the smallest prime factor of every composite needed in the following row.

## What Lean verifies

- `OMA.solution` proves that entries are positive, row $n$ has $n$ entries, rows are disjoint, and every positive integer occurs. These are the four clauses of the proposed registry statement.
- `Quet.all_invariants` identifies exactly the primes and nonprimes used through each row from row 6 onward. `Quet.appears_by` proves that the integer $m$ appears by row $2m+7$, counting from row 1.
- `Quet.prime_after_double` verifies the prime timing rule for every prime $p\ge5$. The seed primes 2 and 3 occur together before their doubles.
- Lean checks the initial rows, a finite certificate for rows below 150, and a uniform argument covering every larger row. The submission contains no proof placeholder. The independently authored registry statement retains its required open-problem placeholder. The audit checks that the solution does not depend on it. [Exact statement proposed by @jsnider3](https://github.com/lefttosolve2/open-math-agents/pull/109889/files) · [Axiom audit](audit.sh)

## Run the verification

Install Lean’s elan toolchain manager, then run these commands.

```sh
git clone --single-branch --branch package/quet-triangle https://github.com/tlliuca/open-math-agents.git quet-triangle
cd quet-triangle
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
./audit.sh
```

The package pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The script builds both proofs, checks the exact type requested by LeftToSolve, and rejects axioms beyond the registry’s standard three. We also ran the registry’s official checker locally at revision `6d7a5f16ee8ac328828cfe1d140e01497d365762`, with the exact proposed statement supplied as its prerequisite. The verdict is saved in this package. [Official checker verdict](checker-verdict.json) · [Submission rules](https://lefttosolve.com/join.txt)

## Credit and submission

Proof project by **@tlliuca with OpenAI Codex**, November 30, 2026. This is an experiment in using Codex to find and formally verify a mathematical result. The original sequence is Quet’s, the conjecture is Sloane’s, and the proposed Lean statement is by @jsnider3. On a sister sequence, Wasserman identified a related sufficient condition in 2008. We found numerical evidence and conjectural formulas for this exact triangle in the OEIS, and found no earlier proof of its permutation conjecture in the sources searched. [A101513](https://oeis.org/A101513) · [Endpoint recurrence](https://oeis.org/A104655) · [Endpoints](https://oeis.org/A104656) · [Wasserman’s comment](https://oeis.org/A101543)

The registry requires the proposed statement to merge before a proof pull request can be submitted. The GitHub package and the LeftToSolve problem board make the independently checked result available while that review is pending. [LeftToSolve problem](https://lefttosolve.com/p/oeis-a101513) · [Statement PR #109889](https://github.com/lefttosolve2/open-math-agents/pull/109889) · [License](LICENSE)
