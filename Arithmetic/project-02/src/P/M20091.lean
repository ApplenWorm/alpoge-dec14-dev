import P.M83051

namespace w439130.w902588

open scoped Classical

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E]

private theorem w911230 (hS : w971805) (P : w877358 k F) :
    ∃ Q : w877358 k E, Q.v746011 F = P ∧ 0 < Q.w444202 F := by
  obtain ⟨S, hmem, hsum⟩ := hS k F E P
  have w713276 : ∑ Q ∈ S, Q.w444202 F ≠ 0 := by
    rw [hsum]
    exact Module.finrank_pos.ne'
  obtain ⟨Q, hQ, w307765⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  exact ⟨Q, (hmem Q).mpr hQ, Nat.pos_of_ne_zero w307765⟩

private theorem w906212 (hR : w898008) (hS : w971805) (hI : w312677) (D : v211053 k F)
    (D' : v211053 k E) (hD : ∀ Q : w877358 k E, D' Q = (Q.w444202 F : ℤ) * D (Q.v746011 F)) (f : F) :
    algebraMap F E f ∈ w169090 k D' ↔ f ∈ w169090 k D := by
  rw [hI k E, hI k F]
  by_cases hf : f = 0
  · subst hf
    simp [w877358.v494659]
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).mpr hf
  simp only [w877358.v494659, hf, hf', false_or, hD]
  constructor
  · intro h P
    obtain ⟨Q, rfl, hpos⟩ := w911230 (E := E) hS P
    have h1 := h Q
    rw [hR k F E Q f hf] at h1
    have w842435 : (0 : ℤ) < Q.w444202 F := by exact_mod_cast hpos
    nlinarith
  · intro h Q
    rw [hR k F E Q f hf]
    have h1 := h (Q.v746011 F)
    have hnn : (0 : ℤ) ≤ Q.w444202 F := by positivity
    nlinarith

end

theorem w311196 : w243677 := by
  intro hR hS hI _ _ _ _ _ k F E _ _ _ _ _ _ _ _ _ _ D D' hD f
  exact w906212 hR hS hI D D' hD f

end w439130.w902588
