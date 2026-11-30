import Proof

namespace Quet

open OMA.S_oeis_a101513

private theorem early_double_states :
    st 2 = ({4,6,8}, {1,2,3,4,6,8}) ∧
    st 3 = ({9,10,12,14}, {1,2,3,4,6,8,9,10,12,14}) ∧
    st 4 = ({5,7,15,16,18}, {1,2,3,4,5,6,7,8,9,10,12,14,15,16,18}) := by
  have step {k B : ℕ} {cur used next used' : Finset ℕ}
      (prev : st (k+1) = (cur,used))
      (cards : ((Finset.Icc 1 B).filter (eligible cur used)).card = k+3)
      (vals : (Finset.Icc 1 B).filter (eligible cur used) = next)
      (un : used ∪ next = used') : st (k+2) = (next,used') := by
    rw [st_step, prev]
    simp only
    rw [first_eq_filter cards, vals, un]
  have s1 : st 1 = ({2,3},{1,2,3}) := rfl
  have s2 : st 2 = ({4,6,8},{1,2,3,4,6,8}) :=
    step (k:=0) (B:=8) s1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 : st 3 = ({9,10,12,14},{1,2,3,4,6,8,9,10,12,14}) :=
    step (k:=1) (B:=14) s2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨s2, s3, step (k:=2) (B:=18) s3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem used_exact_four {n : ℕ} (hn : 4 ≤ n) :
    (st (n-1)).2 = modelUsed (E (n-1)) (E n) := by
  by_cases h6 : 6 ≤ n
  · exact (all_invariants n h6).1
  · obtain ⟨_,h3,h4⟩ := early_double_states
    interval_cases n <;> first
      | (change (st 3).2 = _; rw [h3]; decide +kernel)
      | (change (st 4).2 = _; rw [h4]; decide +kernel)

/-- Except for the two seeded primes, the double of every prime appears
exactly one row before the prime itself. -/
theorem prime_after_double {p k : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p)
    (hd : 2*p ∈ row k) : p ∈ row (k+1) := by
  by_cases hk : 4 ≤ k
  · have hn : ¬Nat.Prime (2*p) := Nat.not_prime_mul (by decide) hp.ne_one
    have older := used_exact_four hk
    have current : (st k).2 = modelUsed (E k) (E (k+1)) := by
      simpa using used_exact_four (n:=k+1) (by omega)
    have newer : (st (k+1)).2 = modelUsed (E (k+1)) (E (k+2)) := by
      simpa using used_exact_four (n:=k+2) (by omega)
    have hprev : 2*p ∉ (st (k-1)).2 := by
      obtain ⟨l, rfl⟩ : ∃ l, k = l+2 := ⟨k-2, by omega⟩
      exact (row_mem_eligible hd).2.1
    rw [older] at hprev
    have hlo : E k < 2*p := by
      by_contra! h
      exact hprev (mem_modelUsed.mpr ⟨by omega, Or.inl ⟨hn,h⟩⟩)
    have hcur := row_subset_used k hd
    rw [current, mem_modelUsed] at hcur
    have hhi : 2*p ≤ E (k+1) := by tauto
    have hnew : p ∉ (st k).2 := by
      rw [current, mem_modelUsed]
      simp [hp]
      omega
    have hused : p ∈ (st (k+1)).2 := by
      rw [newer, mem_modelUsed]
      exact ⟨hp.pos, Or.inr ⟨hp, by omega⟩⟩
    obtain ⟨j,hj,hmem⟩ := exists_row_of_used hused
    by_cases hle : j ≤ k
    · exact (hnew (used_mono hle (row_subset_used j hmem))).elim
    · rwa [show j = k+1 by omega] at hmem
  · obtain ⟨h2,h3,h4⟩ := early_double_states
    interval_cases k
    · change 2*p ∈ ({1} : Finset ℕ) at hd
      simp at hd
    · change 2*p ∈ ({2,3} : Finset ℕ) at hd
      simp at hd
      omega
    · unfold row at hd
      rw [h2] at hd
      simp at hd
      omega
    · unfold row at hd ⊢
      change p ∈ (st 4).1
      rw [h3] at hd
      rw [h4]
      simp at hd ⊢
      have h6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
      omega

end Quet
