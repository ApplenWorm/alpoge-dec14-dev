import Mathlib

namespace w439130.w705092.w541206.w295382

theorem w872562 {L B ι : Type} [Field L] [IsAlgClosed L] [CommRing B] [Algebra L B]
    [Algebra.FiniteType L B] (s : ι → B) :
    Ideal.span (Set.range s) = ⊤ ↔ ∀ χ : B →ₐ[L] L, ∃ i, χ (s i) ≠ 0 := by
  constructor
  · intro h χ
    by_contra hχ
    push Not at hχ
    have hle : Ideal.span (Set.range s) ≤ RingHom.ker χ := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hχ i
    rw [h] at hle
    have h1 : (1 : B) ∈ RingHom.ker χ := hle Submodule.mem_top
    simp at h1
  · intro h
    by_contra w713276
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
    let _ : Field (B ⧸ M) := Ideal.Quotient.field M
    have : Algebra.FiniteType L (B ⧸ M) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L M)
        (Ideal.Quotient.mkₐ_surjective L M)
    have : Module.Finite L (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (B ⧸ M)
    have hbij : Function.Bijective (algebraMap L (B ⧸ M)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : L ≃ₐ[L] B ⧸ M := AlgEquiv.ofBijective (Algebra.ofId L (B ⧸ M)) hbij
    obtain ⟨i, hi⟩ := h ((e.symm : B ⧸ M →ₐ[L] L).comp (Ideal.Quotient.mkₐ L M))
    apply hi
    have hs : s i ∈ M := hle (Ideal.subset_span ⟨i, rfl⟩)
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hs]

end w439130.w705092.w541206.w295382
