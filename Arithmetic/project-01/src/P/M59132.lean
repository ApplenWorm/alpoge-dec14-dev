import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.C
open scoped TensorProduct
noncomputable section

theorem v062926 {Φ Ω : Type} [Field Φ] [Field Ω] [Algebra Φ Ω] [CharZero Φ] [IsAlgClosed Ω] (x : Ω) (hx : IsAlgebraic Φ x)
    (h : ∀ σ : Ω ≃ₐ[Φ] Ω, σ x = x) : x ∈ Set.range (algebraMap Φ Ω) := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis Φ Ω
  let R := MvPolynomial b Φ
  let F := FractionRing R
  let φ : R →ₐ[Φ] Ω := MvPolynomial.aeval Subtype.val
  have hφ : Function.Injective φ := hb.1
  let ψ : F →ₐ[Φ] Ω := IsFractionRing.liftAlgHom hφ
  have hψ : ∀ P, ψ (algebraMap R F P) = φ P := fun P => by simp [ψ]
  have hF : ∃ y, ψ y = x := by
    haveI := hb.isAlgebraic_field
    let K := IntermediateField.adjoin Φ (Set.range (Subtype.val : b → Ω))
    haveI : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois K Ω := {}
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1
      ((InfiniteGalois.mem_bot_iff_fixed (k := K) x).2 fun f => h (f.restrictScalars Φ))
    refine (show K ≤ ψ.fieldRange from IntermediateField.adjoin_le_iff.2 ?_) y.2
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap R F (MvPolynomial.X i), (hψ _).trans (MvPolynomial.aeval_X _ _)⟩
  obtain ⟨y, rfl⟩ := hF
  have key : ∀ y : F, IsAlgebraic Φ y → ∃ P, algebraMap R F P = y := fun y hy =>
    IsIntegrallyClosed.algebraMap_eq_of_integral hy.isIntegral.tower_top
  have hy : IsAlgebraic Φ y := (isAlgebraic_algHom_iff ψ ψ.injective).1 hx
  by_cases h0 : y = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨Q, hQ⟩ := key _ hy.inv
  obtain ⟨P, rfl⟩ := key _ hy
  have : IsUnit P := IsUnit.of_mul_eq_one Q (IsFractionRing.injective R F (by rw [map_mul, hQ, mul_inv_cancel₀ h0, map_one]))
  obtain ⟨c, -, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 this
  exact ⟨c, ((hψ _).trans (MvPolynomial.aeval_C _ _)).symm⟩

end
end w955610.C
