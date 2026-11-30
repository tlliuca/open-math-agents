# Grimm’s conjecture through length 64

**Every run of at most 64 consecutive composite positive integers admits a different prime divisor for each term, regardless of where the run starts.** An exhaustive Python calculation establishes this bounded-length result. A separate Lean proof shows that any three equally spaced terms in a composite run of *arbitrary* length admit three distinct prime divisors. The general conjecture remains open. [Verifier](verify_grimm.py) · [Lean proof](../../reductions/Grimm.grimm_conjecture.R2.lean) · [Erdős Problems, #375](https://www.erdosproblems.com/375)

Grimm posed the problem in 1969. For example, the consecutive composites 24, 25, 26, 27 and 28 can be assigned 2, 5, 13, 3 and 7, respectively. Laishram and Shorey proved the conjecture for every run starting at $n+1$ with $n\le 19{,}236{,}701{,}629$. Their work uses the maximum prime exponent argument below. The bound of 64 here is on the **number of terms**. We make no claim that 64 is a record. [Grimm’s paper](https://doi.org/10.1080/00029890.1969.12000430) · [Laishram and Shorey, Theorem 1 and its proof](https://www.isid.ac.in/~shanta/PAPERS/Grimm-IJNT.pdf)

## Why a finite computation covers every starting integer

Set $K=64$ and $L=\operatorname{lcm}(1,\ldots,K-1)$. Call a selection of terms *deficient* if it has fewer distinct prime divisors in total than it has terms. Hall’s marriage theorem says that a run fails Grimm’s conjecture exactly when it contains a deficient selection.

For each available prime $p$ of a deficient selection, mark one term in which the exponent of $p$ is greatest. There are too few primes to mark every term. Pick an unmarked term $m$. For each prime power $p^e$ exactly dividing $m$, the term marked by $p$ is a different multiple of $p^e$. Hence $p^e$ divides their distance. Every such distance is between 1 and $K-1$, so every prime power exactly dividing $m$ divides $L$. It follows that **$m$ divides $L$**.

This gives a finite list of possible witnesses. The verifier checks each composite divisor $m$ of $L$ as follows.

1. Every eligible run containing $m$ lies in $[m-K+1,m+K-1]$. Trim the interval at known primes on either side and discard integers below 2. The code finds these prime barriers by an ordinary sieve. Ignoring primes beyond the sieve can only enlarge the interval being checked.
2. Strip all prime factors below $K$ from each integer in that interval. For the terms left with residue 1, construct a matching to distinct small primes and verify each assigned divisor. A matching for this entire set restricts to the terms of any eligible run through $m$.
3. Each remaining term of the run has a prime factor at least $K$. That prime cannot divide another term of the same run, since their nonzero difference is less than $K$. These primes complete the assignment.

There are 3,538,944 divisors to consider before removing 1 and the 18 primes below 64. All 3,538,925 remaining cases passed. The largest small-prime matching in one checked neighborhood had 15 terms. This exhaustive part uses exact integer arithmetic in Python.

## What Lean proves for arbitrary run lengths

The argument with marked terms gives a more precise statement. Some term $m$ of any deficient set divides the least common multiple of **its own distances to the other selected terms**. Consequently, if all pairwise distances divide a positive integer $D$ smaller than every selected term, every subset satisfies Hall’s condition. The selected terms then admit distinct prime divisors.

For three equally spaced terms $a,a+d,a+2d$ inside a composite run, the only positive distances are $d$ and $2d$. Bertrand’s postulate gives $2d<a$, since otherwise a prime strictly between $a$ and $2a$ would lie in the run. Taking $D=2d$ proves the three-term result.

The Lean file proves these statements and reduces the full conjecture to one remaining assertion, named `H2`. A smallest deficient selection would have at least three terms, exactly one fewer prime than terms, every prime appearing in at least two terms, and the distance divisibility property above. The unresolved step is to exclude such selections inside arbitrary composite runs. For instance, the selection 6, 8, 9 meets all of those arithmetic conditions. The prime 7 breaks the surrounding run. [Formal reduction](../../reductions/Grimm.grimm_conjecture.R2.lean) · [LeftToSolve target](https://lefttosolve.com/p/Grimm.grimm_conjecture)

## Reproduce the checks

From the root of this branch, run the following with Python 3.8 or later. Only the standard library is needed.

```sh
python3 research/grimm/verify_grimm.py 64
```

Expected output from a successful run is

```text
K=64  L=591133442051411133755680800  divisors=3538944
composite pivots checked=3538925  largest small-prime matching=15
```

The Lean reduction uses the registry’s pinned formal-conjectures revision `9097e2f90e66` and Lean 4.33.1. With the registry’s Lean environment set up, run the following from its root.

```sh
tools/check.sh reductions/Grimm.grimm_conjecture.R2.lean /tmp/grimm-verdict.json
```

The local checker accepted the conditional reduction. The distance lemma, matching criterion and three-term theorem were also audited individually. Their axioms were `propext`, `Classical.choice` and `Quot.sound`. The length-64 enumeration is reproduced by the Python command above. [Registry setup and submission rules](https://lefttosolve.com/join)
