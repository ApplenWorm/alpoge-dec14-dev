module
public import P.M35896

@[expose] public section

namespace w439130.w979832.w483981

theorem cases : v215992 := by
  intro d x₁ x₂ x₃ x₄ _
  by_cases h : x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨hu, w573381, hw⟩ := h
  have hv' : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr w573381
  have hw' : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr hw
  rcases le_total (w248526 (w008284 (x₁ - x₃))) (w248526 (w008284 (x₁ + x₂))) with h1 | h1 <;>
  rcases le_total (w248526 (w008284 (x₁ - x₄))) (w248526 (w008284 (x₁ + x₂))) with h2 | h2 <;>
  rcases le_total (w248526 (w008284 (x₁ - x₄))) (w248526 (w008284 (x₁ - x₃))) with h3 | h3 <;>
  first
    | exact Or.inl ⟨hu, hv', hw', by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨hv', hu, hw', by omega, by omega⟩)
    | exact Or.inr (Or.inr ⟨hw', hu, hv', by omega, by omega⟩)

end w439130.w979832.w483981
