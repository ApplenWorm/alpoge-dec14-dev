import Mathlib

namespace w439130.w705092.w541206.v476208.w438592.w157996.w949006

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

theorem w249216 [IsAlgClosed L] [Algebra.FiniteType L A] (J : Ideal A) (w513829 : J ≠ ⊤) :
    ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ := by
  obtain ⟨M, hM, w112325⟩ := Ideal.exists_le_maximal J w513829
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType L (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L M) (Ideal.Quotient.mkₐ_surjective L M)
  have _ : Module.Finite L (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (A ⧸ M)
  refine ⟨(IsAlgClosed.lift : A ⧸ M →ₐ[L] L).comp (Ideal.Quotient.mkₐ L M), fun x hx => ?_⟩
  have : Ideal.Quotient.mk M x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (w112325 hx)
  simp [RingHom.mem_ker, this]

end w439130.w705092.w541206.v476208.w438592.w157996.w949006
