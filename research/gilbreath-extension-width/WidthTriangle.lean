import Mathlib

namespace GilbreathWidth

/-- The absolute differences of a sequence of gaps. Row zero consists of the gaps. -/
def gapRow (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => g j
  | r + 1, j => Nat.dist (gapRow g r j) (gapRow g r (j + 1))

/-- Reverse right edge, omitting the bottom cell. `k` and `c` are the
row and column of the starting cell; the walk goes up and right. -/
def rawEdge (g : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, c => gapRow g k (c + 1) :: rawEdge g k (c + 1)

def edgeLetters (g : ℕ → ℕ) (k : ℕ) := (rawEdge g k 0).map (· / 2)

/-- If the lower row has tail zero, the entire tail immediately above is constant. -/
theorem constant_tail_above (g : ℕ → ℕ) (r c : ℕ)
    (hz : ∀ j, 1 ≤ j → j ≤ c → gapRow g (r + 1) j = 0) :
    ∀ j, 1 ≤ j → j ≤ c + 1 → gapRow g r j = gapRow g r 1 := by
  intro j hj hjc
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := Nat.eq_of_dist_eq_zero (hz (t + 1) (by omega) (by omega))
    exact he.symm.trans (ih (by omega) (by omega))

private theorem first_positive_aux (g : ℕ → ℕ) (k c : ℕ)
    (hn : 0 < k + c) (hpos : 0 < g (k+c))
    (hl : ∀ r, r ≤ k → gapRow g r 0 = 1)
    (hz : ∀ j, 1 ≤ j → j ≤ c → gapRow g k j = 0) :
    ∃ tail, (((rawEdge g k c).map (· / 2)).filter (· != 0)) = 1 :: tail := by
  induction k generalizing c with
  | zero =>
    have he := hz c (by omega) (by omega)
    change g c = 0 at he
    simp at hpos
    omega
  | succ r ih =>
    have low := hl (r+1) (by omega)
    change Nat.dist (gapRow g r 0) (gapRow g r 1) = 1 at low
    rw [hl r (by omega)] at low
    simp only [Nat.dist] at low
    have upper := constant_tail_above g r c hz
    have last := upper (c+1) (by omega) (by omega)
    by_cases zero : gapRow g r (c+1) = 0
    · have hp : 0 < g (r+(c+1)) := by
        simpa only [show r + (c + 1) = r + 1 + c by omega] using hpos
      obtain ⟨tail, ht⟩ := ih (c+1) (by omega) hp (fun t h => hl t (by omega))
        (fun j h1 h2 => (upper j h1 h2).trans (last.symm.trans zero))
      refine ⟨tail, ?_⟩
      simpa [rawEdge, zero] using ht
    · have value : gapRow g r (c+1) = 2 := by omega
      exact ⟨(((rawEdge g r (c+1)).map (· / 2)).filter (· != 0)), by simp [rawEdge, value]⟩

/-- For any finite Gilbreath triangle with a positive last gap and at least
three entries, the first nonzero normalized reverse edge entry is one. -/
theorem first_positive_letter (g : ℕ → ℕ) (b : ℕ) (hb : 0 < b)
    (hlast : 0 < g b) (h : ∀ r, r ≤ b → gapRow g r 0 = 1) :
    ∃ tail, ((edgeLetters g b).filter (· != 0)) = 1 :: tail :=
  first_positive_aux g b 0 (by omega) (by simpa using hlast) h (by omega)

/-- Every cell off the left edge is even inside the finite triangle. -/
theorem row_even (g : ℕ → ℕ) (b : ℕ) (h : ∀ r, r ≤ b → gapRow g r 0 = 1) :
    ∀ j r, j + r ≤ b → 0 < j → gapRow g r j % 2 = 0 := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro r hb hj
    have eqn : Nat.dist (gapRow g r j) (gapRow g r (j+1)) = gapRow g (r+1) j := rfl
    simp only [Nat.dist] at eqn
    cases j with
    | zero =>
      rw [h r (by omega),h (r+1) (by omega)] at eqn
      omega
    | succ j =>
      have l := ih r (by omega) (by omega)
      have u := ih (r+1) (by omega) (by omega)
      omega

end GilbreathWidth
