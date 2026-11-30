import FormalConjectures.Wikipedia.Gilbreath

/-!
# Two bounds for the second column of the prime difference triangle

Let row zero list the primes, starting with 2. After the first row every
entry to the right of the leading column is even. There, the absolute
difference of neighbors is congruent modulo four to their sum. Iterating
gives a binomial sum of original prime gaps which predicts the residue
of every entry in this tail. At a dyadic time step, only the two endpoints
are needed. This specializes the parity formula of Chase, Hunter and Tao
(arXiv:2607.08712, Lemma 3.10), credited there to Z. Chase (Mathematische Annalen, 2024),
Lemma 3.5. The two hypotheses ask for upper bounds in the two residue
classes of the second column. Both bounds are necessary, and together
they suffice. Their validity for all rows remains open.
-/

-- Credit: @tlliuca

namespace OMA.R_Gilbreath_gilbreath_conjecture_R2

open Gilbreath Finset

lemma odd_prime_tail (j : ℕ) (hj : 1 ≤ j) : Nat.nth Nat.Prime j % 2 = 1 := by
  rcases (Nat.prime_nth_prime j).eq_two_or_odd with h | h
  · have ht := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime) (show 0 < j by omega)
    simp only [Nat.nth_prime_zero_eq_two] at ht
    omega
  · exact h

lemma tail_even (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) : d k j % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k generalizing j with
    | zero =>
      have h1 := odd_prime_tail j hj
      have h2 := odd_prime_tail (j + 1) (by omega)
      simp only [d]
      omega
    | succ k ih =>
      have h1 := ih j hj
      have h2 := ih (j + 1) (by omega)
      change (Int.natAbs ((d (k + 1) (j + 1) : ℤ) - d (k + 1) j)) % 2 = 0
      omega

lemma dyadic_tail (e k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    d (k + 2 ^ e) j % 4 = (d k j + d k (j + 2 ^ e)) % 4 := by
  induction e generalizing k j with
  | zero =>
    have h1 := tail_even k j hk hj
    have h2 := tail_even k (j + 1) hk (by omega)
    change (Int.natAbs ((d k (j + 1) : ℤ) - d k j)) % 4 = (d k j + d k (j + 1)) % 4
    omega
  | succ e ih =>
    let s : ℕ := 2 ^ e
    have ks : 1 ≤ k + s := hk.trans (Nat.le_add_right _ _)
    have js : 1 ≤ j + s := hj.trans (Nat.le_add_right _ _)
    have h1 := ih (k + s) j ks hj
    have h2 := ih k j hk hj
    have h3 := ih k (j + s) hk js
    have he := tail_even k (j + s) hk js
    change d (k + s + s) j % 4 = (d (k + s) j + d (k + s) (j + s)) % 4 at h1
    change d (k + s) j % 4 = (d k j + d k (j + s)) % 4 at h2
    change d (k + s) (j + s) % 4 = (d k (j + s) + d k (j + s + s)) % 4 at h3
    rw [pow_succ, Nat.mul_two]
    change d (k + (s + s)) j % 4 = (d k j + d k (j + (s + s))) % 4
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    omega


lemma pascal_sum (f : ℕ → ℕ) (r j : ℕ) :
    (∑ t ∈ range (r+1+1), (r+1).choose t * f (j+t)) =
    (∑ t ∈ range (r+1), r.choose t * f (j+t)) +
      ∑ t ∈ range (r+1), r.choose t * f (j+1+t) := by
  have htail := sum_range_succ' (fun t => r.choose t * f (j+t)) (r+1)
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : r < r + 1), zero_mul, add_zero] at htail
  simp only [Nat.choose_zero_right, one_mul, Nat.add_zero] at htail
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.add_zero, Nat.choose_succ_succ', Nat.add_mul, sum_add_distrib]
  rw [htail]
  have hshift : ∀ t, j+1+t = j+(t+1) := by omega
  simp_rw [hshift]
  omega


/-- Row one consists of the ordinary gaps between consecutive primes. -/
lemma first_gap (j : ℕ) : d 1 j = Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j := by
  have h := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime) (Nat.lt_succ_self j)
  change Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) at h
  change ((Nat.nth Nat.Prime (j + 1) : ℤ) - Nat.nth Nat.Prime j).natAbs = Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j
  omega

/-- For any starting row in the triangle's even tail, linear addition
modulo four computes the residue after an arbitrary number of steps. -/
lemma binomial_tail (r k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    d (k+r) j % 4 = (∑ t ∈ range (r+1), r.choose t * d k (j+t)) % 4 := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    have step := dyadic_tail 0 (k+r) j (hk.trans (Nat.le_add_right _ _)) hj
    simp only [pow_zero] at step
    have ha := ih j hj
    have hb := ih (j+1) (by omega)
    rw [pascal_sum (fun t => d k t)]
    rw [← Nat.add_assoc]
    omega

/-- The predictor for the second column is computed directly from the primes. -/
lemma prime_gap_predictor (r : ℕ) :
    d (r+1) 1 % 4 = (∑ t ∈ range (r+1), r.choose t *
      (Nat.nth Nat.Prime (t+2) - Nat.nth Nat.Prime (t+1))) % 4 := by
  have h := binomial_tail r 1 1 (by decide) (by decide)
  simpa only [first_gap, Nat.add_comm 1 r, Nat.add_comm 1 _] using h

/-- In the zero residue class the first excluded positive value is four. -/
def H1 : Prop := ∀ r : ℕ,
    (∑ t ∈ range (r+1), r.choose t *
      (Nat.nth Nat.Prime (t+2) - Nat.nth Nat.Prime (t+1))) % 4 = 0 → d (r+1) 1 < 4

/-- In the two residue class the first excluded larger value is six. -/
def H2 : Prop := ∀ r : ℕ,
    (∑ t ∈ range (r+1), r.choose t *
      (Nat.nth Nat.Prime (t+2) - Nat.nth Nat.Prime (t+1))) % 4 = 2 → d (r+1) 1 < 6

theorem main : H1 → H2 → type_of% @Gilbreath.gilbreath_conjecture := by
  intro h0 h2 k
  have hb (r : ℕ) : d (r + 1) 1 = 0 ∨ d (r + 1) 1 = 2 := by
    have he := tail_even (r+1) 1 (by omega) (by decide)
    have hp := prime_gap_predictor r
    have ha := h0 r
    have hc := h2 r
    omega
  have hall (r : ℕ) : d (r+1) 0 = 1 := by
    induction r with
    | zero => simp [d]
    | succ r ih =>
      change (Int.natAbs ((d (r+1) 1 : ℤ) - d (r+1) 0)) = 1
      rcases hb r with h | h <;> rw [ih, h] <;> decide
  have hk : 0 < (k : ℕ) := k.property
  have hind := hall ((k : ℕ) - 1)
  rwa [Nat.sub_add_cancel hk] at hind

/-- Two adjacent leading ones bound the intervening second-column value. -/
lemma second_column_small (h : ∀ k : ℕ+, d k 0 = 1) (r : ℕ) : d (r + 1) 1 ≤ 2 := by
  have ha := h ⟨r+1, by omega⟩
  have hc := h ⟨r+1+1, by omega⟩
  change d (r+1) 0 = 1 at ha
  change (Int.natAbs ((d (r+1) 1 : ℤ) - d (r+1) 0)) = 1 at hc
  omega

/-- If Gilbreath holds, one remote prime gap predicts the exact second-column
value at a dyadic distance from the first difference row. -/
lemma dyadic_exact (h : ∀ k : ℕ+, d k 0 = 1) (e : ℕ) :
    d (2^e + 1) 1 = (2 + (Nat.nth Nat.Prime (2^e + 2) - Nat.nth Nat.Prime (2^e + 1))) % 4 := by
  have ht := dyadic_tail e 1 1 (by decide) (by decide)
  have hfirst : d 1 1 = 2 := by simp [d]
  rw [Nat.add_comm 1 (2^e), hfirst, first_gap] at ht
  have hbound := second_column_small h (2^e)
  rwa [Nat.mod_eq_of_lt (by omega : d (2^e + 1) 1 < 4)] at ht

/-- The two upper bounds also follow from the conjecture. -/
lemma converse (h : ∀ k : ℕ+, d k 0 = 1) : H1 ∧ H2 := by
  exact ⟨fun r _ => lt_of_le_of_lt (second_column_small h r) (by decide),
    fun r _ => lt_of_le_of_lt (second_column_small h r) (by decide)⟩

end OMA.R_Gilbreath_gilbreath_conjecture_R2
