# Every positive integer occurs in Quet's triangle

Leroy Quet's triangle begins with the rows $1$ and $2,3$. Each subsequent row of length $n$ contains the $n$ smallest unused positive integers that share a prime divisor with at least one entry in the preceding row. On April 22, 2005, N. J. A. Sloane conjectured that every positive integer occurs. We prove this by identifying which composites and which primes occur in each row. [OEIS A101513](https://oeis.org/A101513)

For example, the fourth row is $9,10,12,14$. Its entries make 5 and 7 eligible for the first time, through their doubles 10 and 14. The fifth row is $5,7,15,16,18$.

## A model for the rows

Write $\pi(u)$ for the number of primes at most $u$, including when $u$ is nonintegral. Start with endpoints $E_1=1,E_2=3,E_3=8,E_4=14$. For $n\ge5$, put

$$
P_n=\pi(E_{n-1}/2)-\pi(E_{n-2}/2).
$$

Take the $P_n$ primes whose doubles belong to $(E_{n-2},E_{n-1}]$, followed by the first $n-P_n$ composites above $E_{n-1}$. Let $E_n$ be the last of these composites, and set $w_n=E_n-E_{n-1}$.

This defines every endpoint. Consecutive composites beyond 3 are at most two apart. Thus $w_n\le2n$ whenever the row is defined. The interval of potential primes for the following row contains at most $\lceil w_n/2\rceil\le n$ integers. This leaves at least one place for a composite in row $n+1$. The starting width $w_4=6$ satisfies the same bound. In particular, the $E_n$ are strictly increasing.

In the model, the numbers used through row $n\ge4$ are 1 and the composites through $E_n$, together with precisely the primes through $E_{n-1}/2$. This holds at row 4 by direct inspection. Each later model row adds exactly the two disjoint intervals of composites and primes specified above. Consequently, with $T_n=n(n+1)/2$,

$$
T_n = E_n-\pi(E_n)+\pi(E_{n-1}/2),\qquad T_n\le E_n.
$$

This counting identity uses only the model and can be applied before identifying it with the greedy triangle.

## Why the preceding row has enough prime divisors

We prove the width condition

$$
\lfloor\sqrt{E_{n+1}}\rfloor \le w_n \le E_{n-1}\qquad(n\ge6). \tag{1}
$$

Use a sieve with period $210=2\cdot3\cdot5\cdot7$. In one period, 48 integers are coprime to 210. Put

$$
H(t)=35\,\#\{1\le k\le t:\gcd(k,210)=1\}-8t.
$$

Since $35\cdot48=8\cdot210$, this is periodic. On $0\le t<210$, start at $H(0)=0$ and add 27 if the next index is coprime to 210, subtracting 8 otherwise. The minimum is $-45$ at 10 and the maximum is 53 at 199. Every prime greater than 7 is coprime to 210. Therefore

$$
35(\pi(b)-\pi(a))\le8(b-a)+98\quad(7\le a\le b),\qquad
35\pi(b)\le8b+238.
$$

The second inequality allows 35 apiece for the four small primes. A row contains at most $n$ composites. Applying the interval bound to $(E_{n-1},E_n]$ and the global bound to the counting identity gives

$$
27w_n \le 35n+98,\qquad
54E_n \le 35n(n+1)+476.
$$

Here the width bound is used for $E_{n-1}\ge7$. Halving the endpoints introduces at most one half-unit into the interval length. For $E_{n-2}\ge14$, this gives

$$
35P_n \le 4w_{n-1}+102.
$$

Since $w_n\ge n-P_n$, substitution yields $945w_n\ge805n-3006$. For $n\ge150$, this implies $6(w_n+1)\ge5n$. The endpoint bound then gives $E_{n+1}<25n^2/36\le(w_n+1)^2$, because $5n^2-210n-1092>0$ for $n\ge150$. Also $w_n\le(35n+98)/27\le n(n-1)/2\le E_{n-1}$ in this range.

For $6\le n<150$, evaluate the model recurrence and test (1) directly. The first case gives $E_5=18,E_6=26,E_7=33$. The tight lower bound occurs at $n=9$, where $E_8=44,E_9=52,E_{10}=64$ and $w_9=8$. The final finite case gives $E_{148}=11669,E_{149}=11828,E_{150}=11985$. The following independent check uses integer arithmetic throughout.

~~~python
from math import isqrt

def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))

E = [0, 1, 3, 8, 14]
for n in range(5, 151):
    promotions = sum(prime(k) for k in range(E[-2] // 2 + 1, E[-1] // 2 + 1))
    end = E[-1]
    for _ in range(n - promotions):
        end += 1
        while prime(end):
            end += 1
    E.append(end)

assert all(isqrt(E[n + 1]) <= E[n] - E[n - 1] <= E[n - 1]
           for n in range(6, 150))
~~~

## Identifying the greedy rows

The first six greedy rows can be computed directly. Their endpoints are $1,3,8,14,18,26$ and the sixth row is $20,21,22,24,25,26$. Suppose the rows agree with the model through row $n\ge6$, and write $A=E_{n-1},B=E_n,C=E_{n+1}$.

For any unused composite $x\le C$, its least prime factor $q$ satisfies $q\le\lfloor\sqrt C\rfloor\le B-A\le A$ by (1). The first multiple of $q$ strictly greater than $A$ lies in $(A,B]$. This multiple exceeds $q$, so it is composite and occurs in row $n$. Thus $x$ is eligible. The unused composites through $C$ are exactly those in $(B,C]$.

For an unused prime $p$, we know $2p>A$ from the description of the used set. If it shares a factor with some member $y$ of row $n$, then $p\mid y$. Since $p$ is unused, $y\ge2p$, hence $2p\le B$. Conversely, if $2p\le B$, the composite $2p$ belongs to $(A,B]$ and occurs in row $n$. Therefore the eligible primes are exactly the $P_{n+1}$ primes specified by the model.

The model supplies exactly $n+1$ eligible numbers at or below $C$. The greedy rule selects precisely this set. Induction identifies every row. The increasing integer endpoints are unbounded, so all composites eventually appear, and $E_{n-1}/2$ also tends to infinity, so all primes eventually appear. The seed contains 1. Every entry is selected unused, proving uniqueness as well as existence.

## What the endpoints tell us

For every prime $p\ge5$, the row immediately after $2p$ contains $p$. The two seed primes 2 and 3 already occur in the second row. Lean checks this timing rule separately in [PrimeTiming.lean](PrimeTiming.lean).

The counting identity also recovers Sloane’s endpoint formula. Let $c(j)$ be the $j$th positive nonprime, counting 1 first. Since $E_n$ is composite for $n\ge3$, its index among the nonprimes is $k(n)=E_n-\pi(E_n)$. Thus $c(k(n))=E_n$, $k(3)=4$, and for $n\ge4$,

$$
k(n)=T_n-\pi\!\left(\left\lfloor c(k(n-1))/2\right\rfloor\right).
$$

For example, $E_3=8$ gives $k(4)=10-\pi(4)=8$, and the eighth nonprime is 14, the last entry of row 4. The Lean proof establishes the underlying prefix-count identity as `Quet.E_prefix`. [Lean proof](Proof.lean)

## Earlier work

Sloane's fifth conjecture for this triangle records an endpoint recurrence equivalent to the model above. The associated entries credit Sloane with the proposed formula and Joshua Zucker with numerical checks. For Quet's related triangle beginning with 2, David Wasserman observed on March 27, 2008 that the inequality $E_{n+1}<(w_n+1)^2$ would ensure that each new composite has a prime factor in the preceding row. He reported checking the condition through row 10,000 for that triangle. The present argument proves the width condition at every required row of A101513. [A104655](https://oeis.org/A104655) · [A104656](https://oeis.org/A104656) · [Wasserman's comment on A101543](https://oeis.org/A101543)
