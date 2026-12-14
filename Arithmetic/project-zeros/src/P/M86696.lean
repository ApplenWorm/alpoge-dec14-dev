module

public import P.M70825

@[expose] public section

namespace w920300.w620515

variable {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M] [Algebra M₀ M]

theorem w799063 (K : IntermediateField ℚ M₀) :
    w898837 K M = (K.map (algebraMap M₀ M).toRatAlgHom).fixingSubgroup := by
  ext σ
  change (∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x) ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

theorem w568400 (K₁ K₂ : IntermediateField ℚ M₀) :
    w898837 (K₁ ⊔ K₂) M = w898837 K₁ M ⊓ w898837 K₂ M := by
  simp only [w799063, IntermediateField.map_sup,
    IntermediateField.fixingSubgroup_sup]

theorem w373810 [IsGalois ℚ M] (K₁ K₂ : IntermediateField ℚ M₀) :
    w898837 (K₁ ⊓ K₂) M = w898837 K₁ M ⊔ w898837 K₂ M := by
  have w428092 : (K₁ ⊓ K₂).map (algebraMap M₀ M).toRatAlgHom =
      K₁.map (algebraMap M₀ M).toRatAlgHom ⊓ K₂.map (algebraMap M₀ M).toRatAlgHom := by
    apply SetLike.coe_injective
    simp only [IntermediateField.coe_map, IntermediateField.coe_inf]
    exact Set.image_inter (algebraMap M₀ M).toRatAlgHom.toRingHom.injective
  rw [w799063, w799063,
    w799063, w428092]
  exact congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := M)).map_inf _ _)

end w920300.w620515
