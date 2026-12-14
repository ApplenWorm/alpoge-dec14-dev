module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

theorem w474828 : w237401 := by
  intro x
  by_contra! h
  simp only [Proj.mem_basicOpen, not_not] at h
  apply x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi p hp
  have w477261 : Ideal.span (X '' Set.univ) ≤ x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨j, -, rfl⟩
    fin_cases j
    exacts [h.1, h.2]
  refine w477261 (mem_ideal_span_X_image.2 fun m hm => ?_)
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! w264725
    have hm0 : m = 0 := Finsupp.ext w264725
    have := (mem_homogeneousSubmodule i p).1 hp (mem_support_iff.1 hm)
    simp [hm0] at this
    omega
  exact ⟨j, Set.mem_univ _, hj⟩

end w439130.V.w052580
