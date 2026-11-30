import Mathlib

/-! Reverse folds on normalized nonnegative distances for a Gilbreath sequence. -/

namespace GilbreathWidth

/-- Nonnegative preimages of the distance set under the absolute-difference fold at `a`. -/
def foldStep (s : Finset ℕ) (a : ℕ) : Finset ℕ :=
  (s.image (a + ·)) ∪ ((s.filter (· ≤ a)).image (a - ·))

def normalizedDistances (letters : List ℕ) : Finset ℕ :=
  letters.foldl foldStep {0, 1}

/-- Positive distances admit two reflected extensions and zero admits one. -/
def width (s : Finset ℕ) : ℕ :=
  2 * s.card - (if 0 ∈ s then 1 else 0)

theorem mem_foldStep {s : Finset ℕ} {a x : ℕ} :
    x ∈ foldStep s a ↔ Nat.dist x a ∈ s := by
  simp only [foldStep, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ⟨ht, hta⟩, rfl⟩)
    · rwa [Nat.dist_eq_sub_of_le_right (by omega : a ≤ a + t), Nat.add_sub_cancel_left]
    · rw [Nat.dist_eq_sub_of_le (by omega : a - t ≤ a), Nat.sub_sub_self hta]
      exact ht
  · intro h
    by_cases hx : a ≤ x
    · left
      exact ⟨Nat.dist x a, h, by rw [Nat.dist_eq_sub_of_le_right hx]; omega⟩
    · right
      refine ⟨Nat.dist x a, ⟨h, ?_⟩, ?_⟩ <;> rw [Nat.dist_eq_sub_of_le (by omega : x ≤ a)] <;> omega

@[simp] theorem foldStep_zero (s : Finset ℕ) : foldStep s 0 = s := by
  ext x
  simp [mem_foldStep, Nat.dist_eq_sub_of_le_right (Nat.zero_le x)]

theorem foldStep_interval (a b : ℕ) :
    foldStep (Finset.Icc 0 b) a = Finset.Icc (a-b) (a+b) := by
  ext x
  simp only [mem_foldStep, Finset.mem_Icc]
  rcases le_total x a with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h]
    omega

theorem width_le_step (s : Finset ℕ) (a : ℕ) : width s ≤ width (foldStep s a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  let shifted := s.image (a + ·)
  have hsub : shifted ⊆ foldStep s a := Finset.subset_union_left
  have hcard : shifted.card = s.card := Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hle := Finset.card_le_card hsub
  by_cases hz : 0 ∈ foldStep s a
  · have hzero : 0 ∉ shifted := by
      intro h
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
      omega
    have hle' := Finset.card_le_card (Finset.insert_subset hz hsub)
    rw [Finset.card_insert_of_notMem hzero, hcard] at hle'
    unfold width
    split_ifs <;> omega
  · unfold width
    rw [if_neg hz]
    split_ifs <;> omega

theorem width_le_foldl (l : List ℕ) (s : Finset ℕ) :
    width s ≤ width (l.foldl foldStep s) := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons a t ih => exact (width_le_step s a).trans (ih _)

theorem foldl_filter_nonzero (l : List ℕ) (s : Finset ℕ) :
    (l.filter (· != 0)).foldl foldStep s = l.foldl foldStep s := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a = 0 <;> simp [ha, ih]

private theorem interval_step_width (a b : ℕ) :
    width (foldStep (Finset.Icc 0 b) a) =
      if a ≤ b then 2*(a+b)+1 else 4*b+2 := by
  rw [foldStep_interval]
  simp only [width, Nat.card_Icc, Finset.mem_Icc]
  split_ifs <;> omega

private theorem from_four (l : List ℕ) (pos : ∀ a ∈ l, 0 < a) :
    width (l.foldl foldStep (Finset.Icc 0 4)) ≤ 9 ↔ l = [] := by
  cases l with
  | nil => decide
  | cons a t =>
    simp only [List.foldl_cons, List.cons_ne_nil, iff_false]
    intro h
    have h' := (width_le_foldl t (foldStep (Finset.Icc 0 4) a)).trans h
    have ha := pos a (by simp)
    rw [interval_step_width] at h'
    split_ifs at h' <;> omega

private theorem from_three (l : List ℕ) (pos : ∀ a ∈ l, 0 < a) :
    width (l.foldl foldStep (Finset.Icc 0 3)) ≤ 9 ↔ l = [] ∨ l = [1] := by
  cases l with
  | nil => decide
  | cons a t =>
    have ht : ∀ x ∈ t, 0 < x := fun x hx => pos x (by simp [hx])
    by_cases ha : a = 1
    · subst a
      simp only [List.foldl_cons, foldStep_interval]
      simpa using from_four t ht
    · have ha' := pos a (by simp)
      have hn : ¬ width (t.foldl foldStep (foldStep (Finset.Icc 0 3) a)) ≤ 9 := by
        intro h
        have h' := (width_le_foldl t (foldStep (Finset.Icc 0 3) a)).trans h
        rw [interval_step_width] at h'
        split_ifs at h' <;> omega
      simp [ha, hn]

private theorem from_two (l : List ℕ) (pos : ∀ a ∈ l, 0 < a) :
    width (l.foldl foldStep (Finset.Icc 0 2)) ≤ 9 ↔ l = [] ∨ l = [1] ∨ l = [2] ∨ l = [1,1] := by
  cases l with
  | nil => decide
  | cons a t =>
    have ht : ∀ x ∈ t, 0 < x := fun x hx => pos x (by simp [hx])
    by_cases ha : a = 1
    · subst a
      simp only [List.foldl_cons, foldStep_interval]
      simpa using from_three t ht
    · by_cases hb : a = 2
      · subst a
        simp only [List.foldl_cons, foldStep_interval]
        simpa using from_four t ht
      · have ha' := pos a (by simp)
        have hn : ¬ width (t.foldl foldStep (foldStep (Finset.Icc 0 2) a)) ≤ 9 := by
          intro h
          have h' := (width_le_foldl t (foldStep (Finset.Icc 0 2) a)).trans h
          rw [interval_step_width] at h'
          split_ifs at h' <;> omega
        simp [ha, hb, hn]

/-- The complete list of small-width nonzero positive edge patterns, after the first positive letter is known to be one. -/
theorem classify_small_width (letters : List ℕ)
    (hfirst : ∃ l, letters.filter (· != 0) = 1 :: l) :
    width (normalizedDistances letters) ≤ 9 ↔
      letters.filter (· != 0) ∈ [[1], [1,1], [1,2], [1,1,1]] := by
  obtain ⟨l, hl⟩ := hfirst
  have hpos : ∀ a ∈ l, 0 < a := by
    intro a ha
    have hmem : a ∈ letters.filter (· != 0) := hl ▸ List.mem_cons_of_mem _ ha
    have hne : a ≠ 0 := by simpa using (List.mem_filter.mp hmem).2
    omega
  have hstart : ({0,1} : Finset ℕ) = Finset.Icc 0 1 := by decide
  unfold normalizedDistances
  rw [← foldl_filter_nonzero letters, hl, List.foldl_cons, hstart, foldStep_interval]
  simpa using from_two l hpos

private theorem sum_filter_nonzero (l : List ℕ) : (l.filter (· != 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0 <;> simp [ha, ih]

private theorem words_sum_le_two (l : List ℕ) (pos : ∀ a ∈ l, 0 < a) (h : l.sum ≤ 2) :
    l = [] ∨ l = [1] ∨ l = [2] ∨ l = [1,1] := by
  cases l with
  | nil => simp
  | cons a l =>
    have ha := pos a (by simp)
    cases l with
    | nil =>
      simp at h ⊢
      omega
    | cons b l =>
      have hb := pos b (by simp)
      cases l with
      | nil =>
        simp at h ⊢
        omega
      | cons c l =>
        have hc := pos c (by simp)
        simp only [List.sum_cons] at h
        omega

/-- The extension width truncated at ten depends only on the sum of edge letters. -/
theorem capped_width (letters : List ℕ)
    (hfirst : ∃ l, letters.filter (· != 0) = 1 :: l) :
    min (width (normalizedDistances letters)) 10 = min (3 + 2 * letters.sum) 10 := by
  let w := letters.filter (· != 0)
  have hs : letters.sum = w.sum := (sum_filter_nonzero letters).symm
  have hw : width (normalizedDistances letters) = width (normalizedDistances w) :=
    congrArg width (foldl_filter_nonzero letters {0,1}).symm
  by_cases hm : w ∈ [[1], [1,1], [1,2], [1,1,1]]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h <;> rw [hw, hs, h] <;> decide
  · have hwidth : ¬width (normalizedDistances letters) ≤ 9 :=
      fun h => hm ((classify_small_width letters hfirst).mp h)
    have hsum : ¬letters.sum ≤ 3 := by
      intro h
      obtain ⟨l, hl⟩ := hfirst
      change w = 1 :: l at hl
      have hpos : ∀ a ∈ l, 0 < a := by
        intro a ha
        have hmem : a ∈ w := hl ▸ List.mem_cons_of_mem _ ha
        have hne : a ≠ 0 := by simpa using (List.mem_filter.mp hmem).2
        omega
      rw [hs, hl, List.sum_cons] at h
      rcases words_sum_le_two l hpos (by omega) with hl' | hl' | hl' | hl' <;>
        apply hm <;> simp [hl, hl']
    omega

end GilbreathWidth
