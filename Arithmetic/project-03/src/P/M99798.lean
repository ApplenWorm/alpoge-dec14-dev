module
public import P.M50270

public section

namespace w439130.w611278.w141474

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem w568093 {ι R : Type} [CommRing R]
    {I : Ideal (MvPolynomial ι R)} (h : ∀ H ∈ I, ∀ m, homogeneousComponent m H ∈ I) :
    I.IsHomogeneous (homogeneousSubmodule ι R) := fun i r hr => by
  convert h r hr i using 1
  exact decomposition.decompose'_apply r i

theorem w609336 : w742487 := by
  intro B T ι _ _ φ 𝔞 w197232
  have hI := (w568093 w197232).toIdeal_homogeneousCore_eq_self
  have w513829 : (𝔞.map (MvPolynomial.map φ)).IsHomogeneous (homogeneousSubmodule ι T) := by
    rw [← hI]
    change (Ideal.span _).map _ |>.IsHomogeneous _
    rw [Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨⟨a, d, hd⟩, -, rfl⟩, rfl⟩
    exact ⟨d, (mem_homogeneousSubmodule d _).2 (((mem_homogeneousSubmodule d a).1 hd).map φ)⟩
  exact fun H hH m => homogeneousComponent_mem_of_mem w513829 hH m

end w439130.w611278.w141474
