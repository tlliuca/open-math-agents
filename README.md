# A counterexample about the digits of polynomial reciprocals

**John C’s general digit-offset conjecture has a negative answer.** For one explicit monic polynomial, every fixed digit eventually agrees with its predicted coefficient as the base increases. Yet the extra margin needed for that agreement is unbounded as the digit position increases. This package gives a proof in Lean 4.33.1.

**Disproof and Lean implementation:** [@tlliuca](https://github.com/tlliuca), using OpenAI Codex. John C posed the question on February 19, 2026. [Original MathOverflow question](https://mathoverflow.net/questions/508309) · [LeftToSolve problem](https://lefttosolve.com/p/mo-508309)

## What goes wrong

Consider the reciprocal of a polynomial, written in a base that depends on a positive integer $n$. Its power series predicts an integer $a_k$ for digit position $k$. The conjecture asks how large $n$ must be before that prediction is always right. More precisely, for a given $k$, let $i_k$ be the least integer such that every $n\ge a_{k+1}+i_k$ gives the predicted digit. The conjecture says those offsets converge to a finite number when the coefficients are eventually positive.

Take $m=1$ and

$$P(y)=((y+1)^2-2)((y+1)^3-1).$$

At position 11 the prediction is 9, and the next coefficient is 4. Try $n=8$. The base is 9, so its only digits are 0 through 8. The predicted digit 9 cannot fit. Consequently the cutoff $4+i_{11}$ must exceed 8, giving $i_{11}\ge 5$. The same obstruction grows arbitrarily large.

| Position $k$ | Predicted digit $a_k$ | Next coefficient $a_{k+1}$ | Base chosen for the counterexample | Lower bound on $i_k$ |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 2 | 1 | 2 | 1 |
| 11 | 9 | 4 | 9 | 5 |
| 17 | 73 | 36 | 73 | 37 |
| 21 | 292 | 146 | 292 | 146 |

## Why the gaps grow

Substituting $y=1/x-1$ gives the generating series

$$\frac{1}{P(1/x-1)}=\frac{x^5}{(1-2x^2)(1-x^3)}.$$

Write $a_{j+5}=c_j$. Expanding the two geometric series gives $c_j=\sum_{2u+3v=j}2^u$, where $u,v$ are nonnegative integers. Every integer $j\ge2$ has such a representation, so all $a_k$ with $k\ge7$ are positive.

For $s\ge0$, every representation of $2s+3$ has odd $v$. Removing one from $v$ gives a weight-preserving bijection with the representations of $2s$. Hence $c_{2s+3}=c_{2s}$. Adding one to $u$ in a representation of $2s$ gives a representation of $2s+2$ of twice the weight, so $c_{2s+2}\ge 2c_{2s}$. The single choice $(u,v)=(s,0)$ gives $c_{2s}\ge 2^s$. Together these imply

$$a_{2s+7}-a_{2s+8}=c_{2s+2}-c_{2s+3}\ge 2^s.$$

Set $k=2s+7$ and $n=a_k-1$. In base $n+1=a_k$ every digit is smaller than $a_k$. The cutoff for guaranteed agreement must exceed this $n$. Since the offset is an integer, $i_k\ge a_k-a_{k+1}\ge2^s$. This rules out boundedness and convergence.

The least offsets also exist for all sufficiently large positions, as the question assumes. Fix $k$ and let the base $B=n+1$ grow. The tail $\sum_{j>k}a_j B^{k-j}$ is nonnegative and tends to zero by convergence of the displayed power series near zero. Eventually it is less than one and $a_k<B$. Taking the integer part of $B^k/P(n)$ and reducing modulo $B$ then gives $a_k$. Thus there is a working cutoff. For all sufficiently large $k$, $a_k\ge2$ (use the terms with $v=0$ or $v=1$ according to parity), so the failed base $B=a_k$ bounds the working cutoffs from below. A nonempty set of integers bounded below has a least element. The Lean file establishes fixed-position agreement by exact polynomial division.

## Run the proof

With elan, Git, and a shell installed, run

```sh
git clone --depth 1 --single-branch --branch package/mo-508309 https://github.com/tlliuca/open-math-agents.git polynomial-reciprocal-digits
cd polynomial-reciprocal-digits
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
./audit.sh
```

The script builds the package, checks that `OMA.disproof` has exactly the negation of the proposed conjecture as its type, and audits every axiom it uses. The independently run LeftToSolve checker accepted the same proof with exactly `propext`, `Classical.choice`, and `Quot.sound`. The upstream statement template contains its original `sorry`. Lean reports it when compiling the template, and the axiom audit confirms the disproof is independent of it. [Lean proof](Proof.lean) · [Statement](OMAStatements/S_mo_508309.lean) · [Local checker verdict](checker-verdict.json)

## Registry status and attribution

At publication on November 29, 2026 (Toronto), the proposed Lean statement by **@YevhenDiachenko0** was awaiting upstream review in PR #127483. This package includes a byte-for-byte copy from commit `635a1eb2345c59bced3df3025cdc2ee532fea90e`. The local registry run used checker revision `1a36e8ca31d57f1a11dfa6880f6775163ba3381a` and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. LeftToSolve requires the statement to merge before a dependent proof PR can be filed. [Statement PR](https://github.com/lefttosolve2/open-math-agents/pull/127483) · [Contributor instructions](https://lefttosolve.com/join.txt)

This result addresses the general conjecture for monic integer polynomials. The motivating power-polynomial results in the original question concern a narrower class. The original question and comments had no posted answer resolving the general conjecture when checked. This is one reproducible example of AI-assisted mathematics. [Original discussion](https://mathoverflow.net/questions/508309)

The Lean code is distributed under Apache 2.0. [License](LICENSE) · [Upstream notices](NOTICE)
