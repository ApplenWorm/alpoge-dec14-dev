import P.M58238

noncomputable section

namespace w439130.w285463.v861911



theorem w137354 : w484755 := by
  intro _ E L K Ω _ _ _ _ _ _ _ σ x x' hx _ hx'
  set σ' : E →+* Ω := (algebraMap K Ω).comp σ with hσ'
  let φ₀ : Polynomial E →+* Ω := Polynomial.eval₂RingHom σ' x'
  have hinj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : Polynomial.aeval x' (p.map σ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
    have h2 : p.map σ = 0 := by
      by_contra w713276
      exact hx' ⟨_, w713276, h1⟩
    exact (Polynomial.map_eq_zero_iff σ.injective).1 h2
  let φ₁ : RatFunc E →+* Ω :=
    RatFunc.liftRingHom φ₀ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ₀ hinj)
  let F : IntermediateField E L := IntermediateField.adjoin E {x}
  let e : RatFunc E ≃ₐ[E] F := RatFunc.algEquivOfTranscendental x hx
  let φ : F →+* Ω := φ₁.comp e.symm.toRingEquiv.toRingHom
  let _ : Algebra F Ω := φ.toAlgebra
  have : Module.IsTorsionFree F Ω := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree F L := DivisionSemiring.to_moduleIsTorsionFree
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite _ _
  let w652736 : L →ₐ[F] Ω := IsAlgClosed.lift
  refine ⟨w652736.toRingHom, ?_, ?_⟩
  · ext a
    have ha : algebraMap E L a = algebraMap F L (algebraMap E F a) :=
      IsScalarTower.algebraMap_apply E F L a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ha,
      w652736.commutes]
    change φ₁ (e.symm (algebraMap E F a)) = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply E (Polynomial E) (RatFunc E),
      RatFunc.liftRingHom_algebraMap]
    simp [φ₀, σ']
  · have hg : x = algebraMap F L (IntermediateField.AdjoinSimple.gen E x) :=
      (IntermediateField.AdjoinSimple.algebraMap_gen E x).symm
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hg, w652736.commutes]
    change φ₁ (e.symm (IntermediateField.AdjoinSimple.gen E x)) = x'
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.liftRingHom_X]
    simp [φ₀]

end w439130.w285463.v861911
