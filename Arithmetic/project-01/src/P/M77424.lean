import P.M95339

namespace w217432.w759631

open Filter Height

theorem w985020 (k : w870640) {z : w340002} (h : ∀ g : v419327 k, g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ w340002 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w340002 := IsAlgClosure.isGalois ℚ w340002
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end w217432.w759631
