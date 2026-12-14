import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Algebraic.Cardinality

noncomputable section

namespace w439130.w680124

open Cardinal Set

theorem w973279 {K : Type} [Field K] [CharZero K] {n : ℕ}
    {x : Fin n → K} (hx : IsTranscendenceBasis ℚ x) : #K ≤ ℵ₀ := by
  have := hx.isAlgebraic
  refine (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (range x)) K).trans
    (max_le ?_ le_rfl)
  have hs : Function.Surjective fun p : MvPolynomial (Fin n) ℚ =>
      (⟨MvPolynomial.aeval x p, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩⟩ :
        Algebra.adjoin ℚ (range x)) := by
    rintro ⟨z, hz⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨p, rfl⟩ := hz
    exact ⟨p, rfl⟩
  refine (mk_le_of_surjective hs).trans (MvPolynomial.cardinalMk_le_max.trans ?_)
  simp

theorem w498756 {K : Type} [Field K] [CharZero K] {n : ℕ} {x : Fin n → K}
    (hx : IsTranscendenceBasis ℚ x) {t : K} (ht : IsIntegral ℚ t) {w : ℂ}
    (hw : Polynomial.aeval w (minpoly ℚ t) = 0) : ∃ φ : K →+* ℂ, φ t = w := by
  let ψ : IntermediateField.adjoin ℚ {t} →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ ht).symm
      ⟨w, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero ht, hw⟩⟩
  have hψ : ψ (IntermediateField.AdjoinSimple.gen ℚ t) = w :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ht _
  let _ : Algebra (IntermediateField.adjoin ℚ {t}) ℂ := ψ.toRingHom.toAlgebra
  have hE : #(IntermediateField.adjoin ℚ {t}) ≤ ℵ₀ := by
    have := IntermediateField.isAlgebraic_adjoin_simple ht
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ (IntermediateField.adjoin ℚ {t})
  have : FaithfulSMul (IntermediateField.adjoin ℚ {t}) ℂ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ψ.toRingHom.injective
  obtain ⟨ι, v, w573381⟩ := exists_isTranscendenceBasis' (IntermediateField.adjoin ℚ {t}) ℂ
  have hι : ℵ₀ < #ι := by
    by_contra h
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis' v w573381
    rw [mk_complex] at h1
    exact (not_le.mpr aleph0_lt_continuum)
      (h1.trans (max_le (max_le hE (not_lt.mp h)) le_rfl))
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (IntermediateField.adjoin ℚ {t}) K
  obtain ⟨e⟩ : Nonempty (s ↪ ι) := (Cardinal.le_def _ _).mp
    ((mk_subtype_le _).trans ((w973279 hx).trans hι.le))
  have hz : AlgebraicIndependent (IntermediateField.adjoin ℚ {t}) (v ∘ e) := w573381.1.comp e e.injective
  let ρ := (IsFractionRing.liftAlgHom
    (K := FractionRing (MvPolynomial s (IntermediateField.adjoin ℚ {t})))
    (algebraicIndependent_iff_injective_aeval.mp hz)).comp hs.1.aevalEquivField.symm.toAlgHom
  let _ : Algebra (IntermediateField.adjoin (IntermediateField.adjoin ℚ {t}) (range ((↑) : s → K))) ℂ :=
    ρ.toRingHom.toAlgebra
  have := hs.isAlgebraic_field
  refine ⟨(IsAlgClosed.lift (R := IntermediateField.adjoin (IntermediateField.adjoin ℚ {t})
    (range ((↑) : s → K))) (S := K) (M := ℂ)).toRingHom, ?_⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  change IsAlgClosed.lift (algebraMap (IntermediateField.adjoin (IntermediateField.adjoin ℚ {t})
      (range ((↑) : s → K))) K
      (algebraMap (IntermediateField.adjoin ℚ {t}) _ (IntermediateField.AdjoinSimple.gen ℚ t))) = w
  rw [AlgHom.commutes]
  change ρ _ = w
  rw [ρ.commutes]
  exact hψ

end w439130.w680124
