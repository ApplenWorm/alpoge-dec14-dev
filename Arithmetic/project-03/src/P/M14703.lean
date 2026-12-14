module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w250134

open MvPolynomial

theorem w198547 {F K σ : Type} [Field F] [Field K] [Algebra F K] {z : σ → K}
    (hz : IntermediateField.adjoin F (Set.range z) = ⊤) {I : Ideal (MvPolynomial σ F)}
    (hI : RingHom.ker (aeval z : MvPolynomial σ F →ₐ[F] K) = I) :
    Nonempty (K ≃ₐ[F] FractionRing (MvPolynomial σ F ⧸ I)) := by
  subst hI
  have := RingHom.ker_isPrime (aeval z : MvPolynomial σ F →ₐ[F] K)
  obtain ⟨f, hf, w062960⟩ : ∃ f : (MvPolynomial σ F ⧸ RingHom.ker (aeval z : MvPolynomial σ F →ₐ[F] K)) →ₐ[F] K, Function.Injective f ∧ ∀ p, f (Ideal.Quotient.mk _ p) = aeval z p :=
    ⟨Ideal.kerLiftAlg _, Ideal.kerLiftAlg_injective _, fun p => Ideal.kerLiftAlg_mk _ p⟩
  let : Algebra (MvPolynomial σ F ⧸ RingHom.ker (aeval z : MvPolynomial σ F →ₐ[F] K)) K := f.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial σ F ⧸ RingHom.ker (aeval z : MvPolynomial σ F →ₐ[F] K)) K := (faithfulSMul_iff_algebraMap_injective _ K).mpr hf
  have : IsScalarTower F (MvPolynomial σ F ⧸ RingHom.ker (aeval z : MvPolynomial σ F →ₐ[F] K)) K := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : IsFractionRing (MvPolynomial σ F ⧸ RingHom.ker (aeval z : MvPolynomial σ F →ₐ[F] K)) K := by
    refine IsFractionRing.of_field _ K fun x => ?_
    have hx : x ∈ IntermediateField.adjoin F (Set.range z) := hz ▸ IntermediateField.mem_top
    rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨r, ⟨p, rfl⟩, s, ⟨q, rfl⟩, rfl⟩ := hx
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by change _ = f _ / f _; rw [w062960, w062960]; rfl⟩
  exact ⟨(FractionRing.algEquiv _ K).symm.restrictScalars F⟩

end w439130.w250134
