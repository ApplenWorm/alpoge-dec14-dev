module
public import P.M80619

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w042521

open CategoryTheory AlgebraicGeometry

public theorem w238186 : w150976 := by
  intro L R _ _ _ _ _ A 𝒩 z h
  haveI := w417296 𝒩
  haveI := w483755 𝒩 (IsFractionRing.injective R L)
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
  haveI : Nonempty (𝒩.w630204 ⁻¹ᵁ U) := ⟨⟨_, h.mem_open U.isOpen hz⟩⟩
  rw [w503651] at ht
  have h1 : 𝒩.w630204.app U s = 0 := by
    apply A.toOver.left.germToFunctionField_injective (𝒩.w630204 ⁻¹ᵁ U)
    rw [map_zero]
    exact ht
  rw [Scheme.Hom.app_injective 𝒩.w630204 U (h1.trans (map_zero _).symm), map_zero]

end w439130.w611278.w681870.w042521
