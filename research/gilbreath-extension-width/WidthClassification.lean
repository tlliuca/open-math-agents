import WidthTriangle
import WidthCount
import WidthScaling

/-! A classification of the unrestricted integer extensions of an actual finite
Gilbreath prefix. A prefix of length b+2 uses entries numbered 0 through b+1.
The values of the sequence beyond the prefix are arbitrary. -/

namespace GilbreathWidth

def gaps (s : ℕ → ℤ) (i : ℕ) : ℕ := (s (i+1) - s i).natAbs

def good (s : ℕ → ℤ) (b : ℕ) : Prop :=
  ∀ r ≤ b, gapRow (gaps s) r 0 = 1

def extensions (s : ℕ → ℤ) (b : ℕ) : Set ℤ :=
  {x | good (Function.update s (b+2) x) (b+1)}

private theorem row_agree (g g' : ℕ → ℕ) (b : ℕ) (h : ∀ i ≤ b, g' i = g i)
    (r j : ℕ) (hr : r+j ≤ b) : gapRow g' r j = gapRow g r j := by
  induction r generalizing j with
  | zero => exact h j (by omega)
  | succ r ih =>
    simp only [gapRow, ih j (by omega : r+j ≤ b), ih (j+1) (by omega : r+(j+1) ≤ b)]

private theorem fold_on_edge (g g' : ℕ → ℕ) (b : ℕ)
    (h : ∀ i ≤ b, g' i = g i) (r c : ℕ) (hc : r+c=b) :
    gapRow g' r (c+1) = (rawEdge g r c).foldr Nat.dist (g' (b+1)) := by
  induction r generalizing c with
  | zero => simp [gapRow, rawEdge, ← hc]
  | succ r ih =>
    change Nat.dist (gapRow g' r (c+1)) (gapRow g' r ((c+1)+1)) = _
    rw [row_agree g g' b h r (c+1) (by omega), ih (c+1) (by omega)]
    rfl

private theorem raw_even (g : ℕ → ℕ) (b : ℕ)
    (h : ∀ r ≤ b, gapRow g r 0 = 1) (k c : ℕ) (he : k+c=b) :
    ∀ a ∈ rawEdge g k c, a % 2 = 0 := by
  induction k generalizing c with
  | zero => simp [rawEdge]
  | succ k ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · exact row_even g b h (c+1) k (by omega) (by omega)
    · exact ih (c+1) (by omega) a ht

/-- Equality with the literal set of successful integer extensions, including the
center and candidates below it. -/
theorem extensions_eq (s : ℕ → ℤ) (b : ℕ) (h : good s b) :
    extensions s b = ↑(signedExtensions (s (b+1)) (normalizedDistances (edgeLetters (gaps s) b))) := by
  ext x
  let s' := Function.update s (b+2) x
  have agree (i : ℕ) (hi : i ≤ b) : gaps s' i = gaps s i := by
    simp [gaps, s', Function.update_of_ne (by omega : i+1 ≠ b+2),
      Function.update_of_ne (by omega : i ≠ b+2)]
  have last : gaps s' (b+1) = (x - s (b+1)).natAbs := by
    simp [gaps, s', Nat.add_assoc]
  have old (r : ℕ) (hr : r ≤ b) : gapRow (gaps s') r 0 = 1 :=
    (row_agree _ _ b agree r 0 (by omega)).trans (h r hr)
  have good_iff : good s' (b+1) ↔ gapRow (gaps s') (b+1) 0 = 1 := by
    constructor
    · exact fun hh => hh _ le_rfl
    · intro hh r hr
      rcases Nat.eq_or_lt_of_le hr with rfl | hr'
      · exact hh
      · exact old r (by omega)
  change good s' (b+1) ↔ _ ∈ signedExtensions _ _
  rw [good_iff, mem_signedExtensions]
  unfold edgeLetters normalizedDistances
  rw [unscale_fold _ _ _ (raw_even (gaps s) b h b 0 (by omega))]
  change Nat.dist (gapRow (gaps s') b 0) (gapRow (gaps s') b 1) = 1 ↔ _
  rw [old b le_rfl, fold_on_edge _ _ b agree b 0 (by omega), last]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.dist]
  constructor
  · intro ht
    by_cases hz : (rawEdge (gaps s) b 0).foldr Nat.dist (x - s (b+1)).natAbs = 0
    · exact ⟨0, Or.inl rfl, by omega⟩
    · exact ⟨1, Or.inr rfl, by omega⟩
  · rintro ⟨m, rfl | rfl, hm⟩ <;> omega

/-- Muney, Section 16(5). The finite prefix is given by its actual integer
entries; the cardinality counts all integer continuations preserving the property. -/
theorem near_minimum (s : ℕ → ℤ) (b : ℕ) (hb : 0 < b) (h : good s b)
    (hlast : s b < s (b+1)) :
    (extensions s b).ncard ≤ 9 ↔
      ((edgeLetters (gaps s) b).filter (· != 0)) ∈ [[1], [1,1], [1,2], [1,1,1]] := by
  have hp : 0 < gaps s b := by unfold gaps; omega
  rw [extensions_eq s b h, Set.ncard_coe_finset, card_signedExtensions]
  exact classify_small_width _ (first_positive_letter _ _ hb hp h)

private theorem sum_twice_halves (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 0) :
    l.sum = 2 * (l.map (· / 2)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.map_cons]
    omega

/-- Two more than the sum of all positive-row right endpoints gives the
extension count, with both sides capped at the sharp cutoff ten. The
bottom endpoint equals one and is omitted from rawEdge. -/
theorem capped_extension_count (s : ℕ → ℤ) (b : ℕ) (h : good s b)
    (hlast : s b < s (b+1)) :
    min (extensions s b).ncard 10 = min (2 + (1 + (rawEdge (gaps s) b 0).sum)) 10 := by
  rw [extensions_eq s b h, Set.ncard_coe_finset, card_signedExtensions]
  cases b with
  | zero =>
    change min (width ({0,1} : Finset ℕ)) 10 = 3
    decide
  | succ b =>
    have hp : 0 < gaps s (b+1) := by unfold gaps; omega
    rw [capped_width _ (first_positive_letter _ _ (by omega : 0 < b+1) hp h)]
    have hs := sum_twice_halves _ (raw_even (gaps s) (b+1) h (b+1) 0 (by omega))
    unfold edgeLetters
    omega

end GilbreathWidth
