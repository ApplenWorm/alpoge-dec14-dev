import P.M48891
import P.M15702

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959

private theorem w137327 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := by
  unfold w168457
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · show house ((x : F) * (y : F)) ≤ _
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

private theorem w042721 {F : Type} [Field F] [NumberField F] {a N p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* v608917 p) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w977590 a N G) :
    w042895 a N (w200149 σ G) where
  monic := (hG.monic.map _).map _
  deg := by rw [w200149, (hG.monic.map _).natDegree_map, hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [w200149, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ((hG.hom i hi).map σ).map w933866

theorem w673994 : w498341 := by
  intro ci cg hi hg a N F _ _ G α β lam Λ hD
  obtain ⟨E₁, w371426, hl₁, h₁⟩ := hi a N F G α β lam Λ hD
  obtain ⟨E₂, w463963, hl₂, h₂⟩ := hg a N F G α β lam Λ hD
  refine ⟨E₁ * E₂, mul_ne_zero w371426 w463963, ?_, fun p _ σ hu hp => ?_⟩
  · have := w137327 E₁ E₂
    push_cast
    linarith [add_mul (ci a N : ℝ) (cg a N) (1 + Λ)]
  · rw [map_mul, IsUnit.mul_iff] at hu
    have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
    exact ⟨hD.data.a1, hD.data.N2, w042721 σ hD.form, (hD.data.w605702.of_map hinj).map _,
      h₁ p σ hu.1 hp, h₂ p σ hu.2 hp⟩

theorem w870605 : w340834 w639034 :=
  w673994 _ _ w695798 w725244

end w439130.w906888
