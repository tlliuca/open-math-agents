import WidthFolds

/-! Scaling the ordered reverse folds on an even right anti-diagonal. -/

namespace GilbreathWidth

private theorem dist_double (b p : ℕ) :
    Nat.dist (2*b) (2*p) = 2 * Nat.dist p b := by
  rcases le_total b p with h | h
  · rw [Nat.dist_eq_sub_of_le (by omega : 2*b ≤ 2*p), Nat.dist_eq_sub_of_le_right h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega : 2*p ≤ 2*b), Nat.dist_eq_sub_of_le h]
    omega

private theorem unscale_step (a t : ℕ) (S : Finset ℕ) (ha : a % 2 = 0) :
    (∃ p ∈ foldStep S (a/2), t = 2*p) ↔ ∃ m ∈ S, Nat.dist a t = 2*m := by
  have hscale : a = 2*(a/2) := by omega
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Nat.dist p (a/2), mem_foldStep.mp hp, ?_⟩
    calc
      Nat.dist a (2*p) = Nat.dist (2*(a/2)) (2*p) := congrArg (fun x => Nat.dist x (2*p)) hscale
      _ = _ := dist_double _ _
  · rintro ⟨m, hm, he⟩
    have htscale : t = 2*(t/2) := by
      rcases le_total a t with h | h
      · rw [Nat.dist_eq_sub_of_le h] at he
        omega
      · rw [Nat.dist_eq_sub_of_le_right h] at he
        omega
    have hd : Nat.dist a t = 2 * Nat.dist (t/2) (a/2) := by
      calc
        _ = Nat.dist (2*(a/2)) (2*(t/2)) := congrArg₂ Nat.dist hscale htscale
        _ = _ := dist_double _ _
    have hm' : Nat.dist (t/2) (a/2) = m := by omega
    exact ⟨t/2, mem_foldStep.mpr (hm' ▸ hm), htscale⟩

/-- Halving all even edge weights and the target distances preserves the full fold fiber. -/
theorem unscale_fold (E : List ℕ) (S : Finset ℕ) (y : ℕ)
    (even : ∀ a ∈ E, a % 2 = 0) :
    (∃ m ∈ (E.map (· / 2)).foldl foldStep S, y = 2*m) ↔
      ∃ m ∈ S, E.foldr Nat.dist y = 2*m := by
  induction E generalizing S with
  | nil => rfl
  | cons a es ih =>
    have ha := even a (by simp)
    have hes : ∀ b ∈ es, b % 2 = 0 := fun b hb => even b (by simp [hb])
    simp only [List.map_cons, List.foldl_cons, List.foldr_cons]
    exact (ih (foldStep S (a/2)) hes).trans (unscale_step a (es.foldr Nat.dist y) S ha)

end GilbreathWidth
