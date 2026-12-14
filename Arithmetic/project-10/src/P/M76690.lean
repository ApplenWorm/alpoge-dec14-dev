module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem w589394 {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2)
    (hfin : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M,
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ≠ ⊤) :
    ENNReal.ofReal (w105180 f) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd := by
  have : NeZero M := ⟨by omega⟩
  have : Fintype (SL(2, ℤ) ⧸ Gamma0 M) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold w105180
  rw [finsum_eq_sum_of_fintype, tsum_fintype, ENNReal.ofReal_sum_of_nonneg
    (fun σ _ => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => by positivity))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹
  have hcont : ContinuousOn (fun z : ℂ => ‖g (ofComplex z)‖ ^ 2) {z : ℂ | 0 < z.im} :=
    ((UpperHalfPlane.mdifferentiable_iff.mp
      ((ModularFormClass.holo f).slash 2 _)).continuousOn.norm).pow 2
  have hsub : ((↑) : ℍ → ℂ) '' ModularGroup.fd ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨τ, -, rfl⟩; exact τ.im_pos
  have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖g (ofComplex z)‖ ^ 2)
      (volume.restrict (((↑) : ℍ → ℂ) '' ModularGroup.fd)) :=
    (hcont.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have w476195 : ∀ z : ℂ, ENNReal.ofReal (‖g (ofComplex z)‖ ^ 2) = ‖g (ofComplex z)‖ₑ ^ 2 :=
    fun z => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hint : Integrable (fun z : ℂ => ‖g (ofComplex z)‖ ^ 2)
      (volume.restrict (((↑) : ℍ → ℂ) '' ModularGroup.fd)) := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => by positivity)]
    simp_rw [w476195]
    exact lt_top_iff_ne_top.mpr (hfin σ)
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => by positivity)]
  simp_rw [w476195]
  rfl

end w387988
