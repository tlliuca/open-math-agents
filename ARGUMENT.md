# The zero positions of the inverse period-doubling sequence are nonregular in every base

Let $d_n$ be the parity of the exponent of $2$ in $n+1$. Over $\mathbb F_2$, put $D(X)=\sum_{n\ge0}d_nX^n$ and let $U(X)=\sum_{n\ge0}u_nX^n$ be its compositional inverse. Write $b_0<b_1<\cdots$ for the positions where $u_n=0$. The indexing starts at $b_0=0$, and the sequence begins $0,2,3,4,6,8,9,10,11,12,14$. Rampersad and Stipulanti asked whether this sequence is $k$-regular for some integer $k\ge2$. This is Problem 27 of their published paper and Problem 29 of the preprint. [Journal article](https://cs.uwaterloo.ca/journals/JIS/VOL21/Stipulanti/stip8.pdf) · [Preprint](https://arxiv.org/abs/1807.11899) · [OEIS A317544](https://oeis.org/A317544)

**Theorem.** For every integer $k\ge2$, the parity sequence $(b_j\bmod2)_{j\ge0}$ is not $k$-automatic. Consequently $(b_j)_{j\ge0}$ is not $k$-regular for any integer $k\ge2$.

## Three consecutive even zero positions

Proposition 10 of the journal article gives $u_1=1$ and, for $n\ge0$,
$$
u_{2n}=0,\qquad u_{4n+3}=u_n,\qquad u_{4n+5}=u_{2n+1}.
$$
The last equation is the paper's $u_{4m+1}=u_{2m-1}$ with $m=n+1$. The equations uniquely determine every coefficient because each recursive argument is smaller than its index. [Proposition 10](https://cs.uwaterloo.ca/journals/JIS/VOL21/Stipulanti/stip8.pdf)

Call $x$ a *twin start* if $u_x=u_{x+2}=1$. First observe that $u_n$ and $u_{2n+1}$ cannot both be one. An even $n$ has $u_n=0$. At $n=2m+1$, the two entries are $u_{2m+1}$ and $u_m$, and induction applies.

A twin start must be odd. It cannot be $4n+3$, since the twin would give $u_n=u_{2n+1}=1$. It cannot be $8m+1$, since $u_{8m+3}=u_{2m}=0$. Thus every twin start is $5\pmod8$. The first is $5$. For $x=8m+13$, the recurrences give
$$
u_x=u_{4m+5}=u_{2m+1},\qquad u_{x+2}=u_{2m+3}.
$$
This equivalence removes every twin start larger than $5$ to a smaller one, and maps each smaller twin start $y$ back to $4y+9$. Iteration therefore gives exactly
$$
x_t=2\cdot4^t-3,\qquad t\ge1.
$$

Every even position is a zero, so successive $b_j$ differ by either one or two. Three successive entries of $b$ are all even precisely when they have the form $x-1,x+1,x+3$ for a twin start $x$. We now find the starting indices of these triples.

Let $C(N)$ count the ones at positions strictly below $N$, and let $F_0=0,F_1=1$ be the Fibonacci numbers. Splitting the odd positions below $4m+3$ into the exceptional position $1$ and the classes $4j+3,4j+5$ gives
$$
C(4m+3)=1+C(m)+C(2m+1).
$$
Indeed the coefficients at $4j+3$ reproduce the first $m$ coefficients, while those at $4j+5$ reproduce the odd-indexed coefficients below $2m+1$. Set $A_r=C(2^r-1)+1$. Taking $m=2^r-1$ gives $A_{r+2}=A_{r+1}+A_r$. The initial values $A_1=1,A_2=2$ yield $A_r=F_{r+1}$ for $r\ge1$.

For $N=2^{2t+1}$, the twin ones at $N-3,N-1$ show that $C(N)=F_{2t+2}$. Exactly two of these ones lie at or above the even zero position $N-4$. Its zero-based rank is therefore
$$
J_t=N-4-(F_{2t+2}-2)=2\cdot4^t-F_{2t+2}-2.
$$
We have proved that the set of indices starting a triple of even entries is exactly $\{J_t:t\ge1\}$. Its first four members are $3,22,105,455$.

## What a finite automaton would force

A sequence with finite range is $k$-automatic if a finite automaton outputs its term at $n$ from the base-$k$ digits of $n$. If the parity of $b_n$ were $k$-automatic, such an automaton could record the triple of states at $n,n+1,n+2$. To update that triple on appending a digit $d$, use
$$
kn+d+j=k\big(n+\lfloor(d+j)/k\rfloor\big)+((d+j)\bmod k),\qquad 0\le j\le2.
$$
The quotient $\lfloor(d+j)/k\rfloor$ is at most one. Leading zeros can be ignored by an initial state. Accepting those triples that output three even parities would thus recognize the canonical base-$k$ representations of the $J_t$.

Every infinite recognizable set of natural numbers contains a strictly increasing sequence $z_m$ satisfying $z_{m+1}=qz_m+c$ for fixed integers $q\ge2$ and $c$. To see this, take a sufficiently long accepted digit string. After the first nonzero digit, two prefixes visit the same state, giving a decomposition $uvw$ with nonempty $u,v$. The automaton accepts $uv^m w$ for every $m\ge0$. Their numerical values strictly increase because their canonical representations increase in length. Writing $[s]_k$ for the base-$k$ value of a digit string (zero for the empty string), we obtain
$$
q=k^{|v|},\qquad c=k^{|w|}[v]_k+(1-q)[w]_k.
$$

## The marker indices exclude every such sequence

Write $f(t)=F_{2t+2}$. The Fibonacci recurrence gives $f(t+1)\le3f(t)$, hence $f(t)\le3^t$, and $f(t)$ increases without bound. In particular,
$$
J_{t+1}-4J_t=4f(t)-f(t+1)+6\ge f(t)+6.
$$
The $J_t$ strictly increase, and iteration gives $J_{t+d}\ge4^d J_t+f(t)$ for every $d\ge1$. Fix $q\ge2$. If $4^d\ge q$, then
$$
J_{t+d}-qJ_t\ge f(t).
$$
If $4^d<q$, integrality gives $4^d\le q-1$. Substituting the formula for $J$ gives
$$
J_{t+d}-qJ_t\le-2\cdot4^t+q(3^t+2).
$$
The first lower bound tends to $+\infty$ and the second upper bound tends to $-\infty$, independently of $d$. For an elementary comparison, induction gives $3\cdot4^t\ge(t+3)3^t$. Thus no fixed $c$ can equal $J_{t+d}-qJ_t$ for arbitrarily large $t$. An increasing sequence of marker indices has unbounded $t$, contradicting the consequence of recognizability. This proves that the parity of $b$ is nonautomatic in every base.

## From parity to regularity

The $k$-kernel of $b$ consists of the sequences $n\mapsto b_{k^e n+r}$ for $e\ge0$ and $0\le r<k^e$. Integer $k$-regularity means that their $\mathbb Z$-span is finitely generated. The source's equivalent formulation allows the kernel sequences to lie in the span of an arbitrary finite family, since a subgroup of a finitely generated abelian group is finitely generated. [Rampersad–Stipulanti, §2.2](https://cs.uwaterloo.ca/journals/JIS/VOL21/Stipulanti/stip8.pdf) · [Allouche–Shallit, *The ring of k-regular sequences*](https://doi.org/10.1016/0304-3975%2892%2990001-V)

For clarity, write $g_1,\ldots,g_r$ for generators of the kernel span. Each digit operator $g(n)\mapsto g(kn+d)$ preserves that span, so an integer matrix updates the vector $(g_1(n),\ldots,g_r(n))$ after each digit. Also $b_n$ is an integer linear combination of the entries of this vector because $b$ itself belongs to the kernel. Reducing the vector and matrices modulo two produces a finite automaton for the parity of $b_n$. This contradicts the result just proved, completing the answer to Problem 27. [Proposition 3](https://cs.uwaterloo.ca/journals/JIS/VOL21/Stipulanti/stip8.pdf)
