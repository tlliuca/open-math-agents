import Mathlib

/-!
# Regularity of the zero positions of the inverse period-doubling sequence

Narad Rampersad and Manon Stipulanti, *The Formal Inverse of the Period-Doubling
Sequence*, Journal of Integer Sequences 21 (2018), Article 18.9.1, Problem 27.
The same question is Problem 29 of the arXiv version.

Let D be the generating series over the field with two elements whose coefficient
at n is the parity of the exponent of 2 in n+1. The sequence u consists of the
coefficients of the compositional inverse of D. Proposition 10 gives the recursion
used below. Problem 27 asks whether the increasing sequence of positions of its
zero coefficients is k-regular for some integer base k at least 2.

[Journal article](https://cs.uwaterloo.ca/journals/JIS/VOL21/Stipulanti/stip8.pdf)
[Preprint](https://arxiv.org/abs/1807.11899)
-/

namespace OMA.S_arxiv_1807_11899

/-- Inverse-series coefficient at index n, with false representing zero. -/
def u (n : ℕ) : Bool :=
  if n = 1 then true else
  if n % 2 = 0 then false else
  if n % 4 = 3 then u (n / 4) else u (n / 2 - 1)
termination_by n
decreasing_by all_goals omega

/-- Increasing enumeration of zero positions, indexed starting at 0. -/
noncomputable def b : ℕ → ℕ := Nat.nth fun n => u n = false

/-- Subsequences formed by restricting the index to a residue class modulo a power of k. -/
def kernelSequences (k : ℕ) (s : ℕ → ℤ) : Set (ℕ → ℤ) :=
  {f | ∃ e j : ℕ, j < k^e ∧ f = fun n => s (k^e*n+j)}

/-- An integer sequence is k-regular when its k-kernel spans a finitely generated ℤ-module. -/
def KernelRegular (k : ℕ) (s : ℕ → ℤ) : Prop :=
  (Submodule.span ℤ (kernelSequences k s)).FG

theorem main : ∃ k : ℕ, 2 ≤ k ∧ KernelRegular k (fun n => (b n : ℤ)) := by
  sorry

end OMA.S_arxiv_1807_11899
