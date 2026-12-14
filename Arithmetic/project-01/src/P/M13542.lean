module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open NumberField

namespace w162942

variable (L : Type) [Field L] [NumberField L]

theorem w218852 (x : L) :
    ∑ j, Algebra.trace ℚ L (x * integralBasis L j) • (integralBasis L).traceDual j = x := by
  conv_rhs => rw [← ((integralBasis L).traceDual).sum_repr x]
  simp [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]

open scoped Classical in
theorem w576852 (ι ρ : L →ₐ[ℚ] ℂ) :
    ∑ j, ρ (integralBasis L j) * ι ((integralBasis L).traceDual j) = if ρ = ι then 1 else 0 := by
  classical
  set c : (L →ₐ[ℚ] ℂ) → ℂ := fun ρ => ∑ j, ρ (integralBasis L j) * ι ((integralBasis L).traceDual j) with hc
  have key : ∀ x, ∑ ρ, ρ x * c ρ = ι x := by
    intro x
    conv_rhs => rw [← w218852 L x, map_sum]
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes, hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_eq_sum_embeddings (E := ℂ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul]
    ring
  have hli : LinearIndependent ℂ fun σ : L →ₐ[ℚ] ℂ => ((σ : L →* ℂ) : L → ℂ) :=
    (linearIndependent_monoidHom L ℂ).comp (fun σ : L →ₐ[ℚ] ℂ => (σ : L →* ℂ))
      fun σ τ h => AlgHom.ext fun x => DFunLike.congr_fun h x
  have h0 := Fintype.linearIndependent_iff.mp hli (fun σ => c σ - if σ = ι then 1 else 0) (by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.coe_coe, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_comm (c _), key x, sub_self])
  exact sub_eq_zero.mp (h0 ρ)

theorem w707354 (j) :
    IsIntegral ℤ ((discr L : L) * (integralBasis L).traceDual j) := by
  classical
  have hb : ∀ i, IsIntegral ℤ (integralBasis L i) := fun i => by
    rw [integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  have h1 : (1 : Submodule (𝓞 L) L).restrictScalars ℤ = Submodule.span ℤ (Set.range (integralBasis L)) := by
    ext x
    rw [mem_span_integralBasis, Submodule.restrictScalars_mem, Submodule.mem_one]
    rfl
  have hx : (integralBasis L).traceDual j ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 L) L) := by
    rw [← Submodule.restrictScalars_mem ℤ, Submodule.traceDual_span_of_basis ℤ _ _ h1]
    exact Submodule.subset_span ⟨j, rfl⟩
  have := isIntegral_discr_mul_of_mem_traceDual (A := ℤ) (K := ℚ) (1 : Submodule (𝓞 L) L) hb
    (Submodule.mem_one.mpr ⟨1, map_one _⟩) hx
  convert this using 2
  rw [← coe_discr, Rat.smul_one_eq_cast, Rat.cast_intCast]

end w162942

open w162942

public theorem w303841 : w640836 := by
  intro _ L _
  classical
  let b := integralBasis L
  refine ⟨_, inferInstance, fun j => algebraMap L Dual.w687479 (b j), fun j => algebraMap L Dual.w687479 (b.traceDual j), ?_, ?_, ?_⟩
  · intro j
    refine ⟨(b j).2, ?_, ?_⟩
    · rw [integralBasis_apply]
      exact (RingOfIntegers.isIntegral_coe _).algebraMap
    · have h := (w707354 L j).algebraMap (B := Dual.w687479)
      rw [map_mul, map_intCast] at h
      rcases Int.natAbs_eq (discr L) with hd | hd
      · rwa [hd, Int.cast_natCast] at h
      · rw [hd, Int.cast_neg, Int.cast_natCast, neg_mul] at h
        simpa using h.neg
  · apply (algebraMap Dual.w687479 ℂ).injective
    have h := w576852 L (v929462 L).toRatAlgHom (v929462 L).toRatAlgHom
    simpa [b] using h
  · intro σ hσ
    have w713276 : ((σ : ℂ →+* ℂ).comp (v929462 L)).toRatAlgHom ≠ (v929462 L).toRatAlgHom := by
      intro h
      exact hσ fun c => DFunLike.congr_fun h c
    have h := w576852 L (v929462 L).toRatAlgHom ((σ : ℂ →+* ℂ).comp (v929462 L)).toRatAlgHom
    simpa [b, w713276] using h

end w439130.w611278.v274497
