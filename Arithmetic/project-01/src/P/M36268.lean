module
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

namespace w439130.w056416
open MvPolynomial

theorem w983389 {σ ι R : Type*} [CommRing R] (w : σ → ℕ)
    (f : ι → MvPolynomial σ R) (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous w d)
    {G : MvPolynomial σ R} (hG : G ∈ Ideal.span (Set.range f)) (m : ℕ) :
    weightedHomogeneousComponent w m G ∈ Ideal.span (Set.range f) := by
  classical
  let _ := weightedGradedAlgebra R w
  refine weightedHomogeneousComponent_mem_of_mem R w (Ideal.homogeneous_span _ _ ?_) hG m
  rintro _ ⟨j, rfl⟩
  obtain ⟨d, hd⟩ := hf j
  exact ⟨d, hd⟩

end w439130.w056416
