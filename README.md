# The zero positions of the inverse period-doubling sequence

**There is no integer base in which this sequence is regular. Even the parity of its terms is nonautomatic in every base.** This answers an open question posed by Narad Rampersad and Manon Stipulanti in 2018. It is Problem 27 in their published *Journal of Integer Sequences* paper and Problem 29 in their arXiv preprint. [Published paper](https://cs.uwaterloo.ca/journals/JIS/VOL21/Stipulanti/stip8.pdf) · [Preprint](https://arxiv.org/abs/1807.11899) · [OEIS A317544](https://oeis.org/A317544)

**Solution and Lean formalization** by [@tlliuca](https://github.com/tlliuca), using OpenAI Codex. [Mathematical argument](ARGUMENT.md) · [Lean proof](Proof.lean) · [Official checker's local verdict](checker-verdict.json)

## What the question asks

The paper starts with a classical 0–1 sequence called the period-doubling sequence. A precise algebraic operation, formal power-series inversion under composition, gives a second 0–1 sequence. Now write down the **positions** where that second sequence has a zero, numbering positions from 0. The list begins

```text
0, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16, …
```

The authors knew that the inverted 0–1 sequence could be read by a finite-state machine in base 2. They also knew what happened when they listed the positions of its ones. They left the zero-position list open. Could some base, such as 2 or 10, allow a fixed finite collection of linear update rules to generate that list from the digits of a term's index? This is the mathematical meaning of *regular* here.

## What gives the answer away

Look for three consecutive entries of the list that are all even. The first triple is **4, 6, 8**. It begins at index **3**. The next such triples begin at indices **22, 105, 455, 1902, …**. In fact their starting indices are exactly

$$2\cdot4^t-F_{2t+2}-2,\qquad t=1,2,3,\ldots,$$

where $F_0=0$ and $F_1=1$ are the first Fibonacci numbers.

A finite-state machine recognizing infinitely many indices must eventually revisit a state on some accepted input. Repeating the intervening block of digits then produces an infinite sequence of accepted indices obeying a fixed rule $z_{m+1}=qz_m+c$. The Fibonacci correction in the displayed formula rules out every such sequence. If a machine could tell whether each listed position was even, it could also recognize the starts of three even entries. That contradiction proves the stronger parity result. Reducing any regular integer sequence modulo two would produce just such a machine, so the original question has a negative answer. [Derivation and proof](ARGUMENT.md)

## Reproduce the verification

With Git, elan, and a shell installed, run

```sh
git clone --depth 1 --single-branch --branch package/inverse-period-doubling https://github.com/tlliuca/open-math-agents.git inverse-period-doubling
cd inverse-period-doubling
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
./audit.sh
```

The package pins Lean **4.33.1** and its dependency revisions. The script builds the source and checks both `OMA.disproof` and `PeriodDoubling.parity_unrecognizable` for unexpected axioms. The registry statement template has the single placeholder required of a proposed open question. The disproof uses the type of that question, and the axiom audit verifies its independence from the placeholder. [Formal statement](OMAStatements/S_arxiv_1807_11899.lean) · [Audit script](audit.sh)

An independent local run of LeftToSolve’s checker at revision `93223565baefd1610366d765bc83be2e1307b989`, using formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, accepted the exact negated statement. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. [Checker verdict](checker-verdict.json)

## Sources and registry review

The formal statement takes the recurrence for the inverse coefficients from the authors’ Proposition 10 and uses zero-based increasing enumeration. For regularity it uses the finite generation of the integer span of the full $k$-kernel. The proof establishes the counting formula, the finite-state obstruction, and the contradiction from those definitions. A search of the OEIS entry, citing papers and later publications by the authors located no earlier answer to the zero-position question. [Published article](https://cs.uwaterloo.ca/journals/JIS/VOL21/Stipulanti/stip8.pdf) · [Allouche and Shallit on regular sequences](https://doi.org/10.1016/0304-3975%2892%2990001-V)

The one-file statement of Problem 27 is available on the submission branch. Two earlier submissions under the same article identifier concern Lemma 9, which the authors proved in the paper. The registry requires the statement to land before the dependent disproof PR. [Problem page](https://lefttosolve.com/p/arxiv-1807.11899) · [Proposed Problem 27 statement](https://github.com/tlliuca/open-math-agents/blob/statement/period-doubling-zero-positions/statements/arxiv-1807.11899.lean) · [Submission rules](https://lefttosolve.com/join.txt)

The Lean code is available under Apache 2.0. [License](LICENSE) · [Notices](NOTICE)
