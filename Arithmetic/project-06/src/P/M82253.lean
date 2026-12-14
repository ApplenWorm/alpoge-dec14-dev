module

public import P.M82324

public section

namespace w387988

open WeierstrassCurve

theorem w473408 : w566477 := by
  intro F _ _ W L T hT
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hfix : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ ↦ by
    simpa [w465311, Affine.Point.map_some] using hT σ hσ
  have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz ↦ by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun σ ↦ hz σ σ.2
  have hx := hmem x fun σ hσ ↦ (hfix σ hσ).1
  have hy := hmem y fun σ hσ ↦ (hfix σ hσ).2
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

end w387988
