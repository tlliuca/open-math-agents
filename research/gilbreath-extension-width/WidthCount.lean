import WidthFolds

/-! Reflection identifies normalized distances with integer extensions about a fixed center. -/

namespace GilbreathWidth

/-- A positive normalized distance gives one extension on each side. The
center itself is included once when zero is an admissible distance. -/
def signedExtensions (center : ℤ) (s : Finset ℕ) : Finset ℤ :=
  (s.image (fun m : ℕ => center + 2 * (m : ℤ))) ∪
    ((s.erase 0).image (fun m : ℕ => center - 2 * (m : ℤ)))

theorem mem_signedExtensions {center x : ℤ} {s : Finset ℕ} :
    x ∈ signedExtensions center s ↔ ∃ m ∈ s, (x - center).natAbs = 2 * m := by
  simp only [signedExtensions, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro (⟨m, hm, he⟩ | ⟨m, ⟨_, hm⟩, he⟩)
    · exact ⟨m, hm, by omega⟩
    · exact ⟨m, hm, by omega⟩
  · rintro ⟨m, hm, he⟩
    by_cases hx : center ≤ x
    · exact Or.inl ⟨m, hm, by omega⟩
    · exact Or.inr ⟨m, ⟨by omega, hm⟩, by omega⟩

theorem card_signedExtensions (center : ℤ) (s : Finset ℕ) :
    (signedExtensions center s).card = width s := by
  have hdis : Disjoint (s.image (fun m : ℕ => center + 2 * (m : ℤ)))
      ((s.erase 0).image (fun m : ℕ => center - 2 * (m : ℤ))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨m, _, he⟩ := Finset.mem_image.mp hx
    obtain ⟨n, hn, he'⟩ := Finset.mem_image.mp hy
    have hn0 := (Finset.mem_erase.mp hn).1
    omega
  have hp : Function.Injective (fun m : ℕ => center + 2 * (m : ℤ)) := by
    intro m n he
    dsimp only at he
    omega
  have hm : Function.Injective (fun m : ℕ => center - 2 * (m : ℤ)) := by
    intro m n he
    dsimp only at he
    omega
  rw [signedExtensions, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ hp, Finset.card_image_of_injective _ hm, width]
  by_cases h0 : 0 ∈ s
  · rw [Finset.card_erase_of_mem h0, if_pos h0]
    have hs := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  · rw [Finset.erase_eq_of_notMem h0, if_neg h0]
    omega

end GilbreathWidth
