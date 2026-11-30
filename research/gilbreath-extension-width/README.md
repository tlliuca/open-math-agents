# Which finite Gilbreath sequences have at most nine extensions?

Leila Muney’s Question 16(5) asks for a classification at every length. The answer is a bound on a single sum. Form the triangle of adjacent absolute differences and add the rightmost entries of all rows below the original sequence. Call the sum $A$. **A prefix has at most nine valid integer extensions if and only if $A\le 7$. In that case it has exactly $A+2$ extensions.** [Muney, §16(5)](https://arxiv.org/html/2606.23721v2#S16) · [Lean classification](WidthClassification.lean)

The classical conjecture asks if every initial segment of the primes is a Gilbreath sequence. That question remains open. Muney’s finite question assumes a Gilbreath prefix and asks which next integers can preserve the property. Her paper proves the unique minimum width of five at lengths at least three and asks for the classification through nine. A literature search on November 30, 2026 located the question and those earlier results. Priority for the classification here remains unconfirmed. [Muney, §§11 and 16](https://arxiv.org/html/2606.23721v2#S11) · [Chase, Hunter and Tao on the prime conjecture](https://arxiv.org/abs/2607.08712)

## Definitions and examples

Take a strictly increasing sequence $S=(2,3,s_3,\ldots,s_n)$ with $n\ge2$. Replace each row by the absolute differences of adjacent entries until one cell remains. The sequence is *Gilbreath* if the first entry of every difference row is 1. Its extension set $K_S$ contains **all integers** $x$ for which the triangle for $(S,x)$ still has this property. In particular, $x$ can be equal to or smaller than the last term. The *width* is $|K_S|$.

| Prefix | Rightmost entries of difference rows, top to bottom | $A$ | Width |
|---|---|---:|---:|
| $(2,3)$ | $1$ | 1 | 3 |
| $(2,3,5)$ | $2,1$ | 3 | 5 |
| $(2,3,5,9,11)$ | $2,2,0,1$ | 5 | 7 |
| $(2,3,5,9)$ | $4,2,1$ | 7 | 9 |
| $(2,3,5,7,11,13)$ | $2,2,0,2,1$ | 7 | 9 |
| $(2,3,5,9,15)$ | $6,2,0,1$ | 9 | 10 |

The last example is Muney’s first hole. Among the odd integers from 5 through 25, only 15 fails. It shows why the exact formula $|K_S|=A+2$ cannot be carried one width further. [Muney, Theorem 24](https://arxiv.org/html/2606.23721v2#S10)

## Proof

Let $e_1,\ldots,e_{n-1}$ be the rightmost entries of the positive difference rows in order, starting with the gap between the last two terms. The bottom entry $e_{n-1}$ equals 1.

**1. The first positive normalized weight is 1.** Every entry to the right of the first column of the difference triangle is even. Indeed, a cell to the right has the same parity as the sum of the cell immediately to its left and the cell immediately below that left neighbor. The first column consists of ones, and induction over columns gives the assertion.

For $n\ge3$, read the remaining right-edge entries upward from the bottom, dropping zeros. At least one survives because $e_1$ is positive. Up to the first positive right endpoint, every row encountered has the form $(1,0,\ldots,0)$. To see this, suppose the lower row has that form. All entries after the first in the row above must equal some common $c$, since their adjacent differences are zero. The first difference is $|1-c|=1$, so $c$ is 0 or 2. This argument also covers the row of length two, whose tail has only one entry. A zero right endpoint continues the induction. The first positive one is therefore 2.

Write the *word* $w$ by taking $e_{n-2},\ldots,e_1$ in that order, dividing by two and deleting zeros. Its first letter is 1 and $A=1+2\sum w$.

**2. Track the allowed distances backward.** Appending $x$ creates one new cell at the right of each row. Start with the distance $|x-s_n|$, then successively take its absolute difference with $e_1,e_2,\ldots,e_{n-1}$. All previous left endpoints stay in place. The appended sequence succeeds exactly when this calculation finishes at 1.

Run it backward from that final 1. The bottom fold at $e_{n-1}=1$ has preimages 0 and 2. Since every other weight is even, every subsequent preimage is also even. Divide by two, and begin with the set $T=\{0,1\}$. For each successive letter $a$ of $w$, replace $T$ by

$$Q_a(T)=\{a+t:t\in T\}\ \cup\ \{a-t:t\in T,\ t\le a\}.$$

Zero letters leave $T$ unchanged. At the end, the valid integer extensions are precisely $s_n\pm2t$ for $t\in T$. Their number is $W(T)=2|T|-\mathbf 1_{0\in T}$. This reverse recurrence is Muney’s Proposition 18. [Reverse-tree construction](https://arxiv.org/html/2606.23721v2#S8)

**3. Once the width reaches ten it cannot fall.** The translate $a+T$ preserves cardinality. For $a>0$ it contains only positive numbers. If the new set contains zero, that zero is an additional element outside the translate. Thus $W(Q_a(T))\ge W(T)$, including the case $a=0$.

The first letter 1 changes $\{0,1\}$ into $[0,2]$. For an integer interval $T=[0,b]$ with $b\ge2$, a positive letter $a\le b$ gives $[0,a+b]$. A letter $a>b$ gives $[a-b,a+b]$, entirely positive, with width $2(2b+1)\ge10$. These intervals contain every integer between their endpoints.

It follows that any final width at most nine comes from staying in intervals starting at zero, whose upper endpoints grow by the letters read. The final interval is $[0,1+\sum w]$, so $\sum w\le3$. Conversely, the only positive words starting with 1 of total at most three are $(1)$, $(1,1)$, $(1,2)$ and $(1,1,1)$. Each stays in those intervals, with respective widths 5, 7, 9 and 9. This proves the criterion and the exact width. The remaining prefix of length two has extensions $1,3,5$ by direct calculation.

## Verification

The Lean development constructs the extension set from the actual triangle after replacing the next integer by $x$. The theorem `GilbreathWidth.extensions_eq` identifies that set with the reflected distance set, and `GilbreathWidth.near_minimum` proves the four-word classification for all lengths at least three. The theorem `GilbreathWidth.capped_extension_count` gives the equivalent scalar identity $\min(|K_S|,10)=\min(A+2,10)$, including the prefix of length two. The input sequence may take arbitrary values beyond the finite prefix. [End-to-end proof](WidthClassification.lean) · [Fold classification](WidthFolds.lean) · [Triangle lemmas](WidthTriangle.lean)

The independent Python check constructs each possible extension’s literal triangle. It covers all 28,097 eligible prefixes of lengths two through nine. Their counts by length agree with Muney’s Table 1. Each candidate search is exhaustive because one fold decreases its input by at most its weight, so every successful integer lies within $1+A$ of the last term. [Checker](check_width.py) · [Published enumeration](https://arxiv.org/html/2606.23721v2#S14)

With Lean’s toolchain manager and Python 3.10 or later installed, run these commands from this directory.

```sh
lake update
lake exe cache get
lake build
python3 check_width.py --max-length 9
```

The Lean project pins Lean 4.33.1 and the matching Mathlib commit in its Lake configuration.

## Separate reduction of the prime conjecture

The registry submission proves an equivalence for the classical Gilbreath conjecture. A binomial sum of original prime gaps gives the residue modulo four of the second entry of each difference row. The conjecture is equivalent to two bounds on this entry. It must be below four when its residue is zero, and below six when its residue is two. Both universal bounds remain open. The congruence specializes the parity formula in Chase, Hunter and Tao, Lemma 3.10, citing Chase, Lemma 3.5. [Lean reduction](../../reductions/Gilbreath.gilbreath_conjecture.R2.lean) · [Parity formula](https://arxiv.org/html/2607.08712v1#S3) · [LeftToSolve target](https://lefttosolve.com/p/Gilbreath.gilbreath_conjecture)
