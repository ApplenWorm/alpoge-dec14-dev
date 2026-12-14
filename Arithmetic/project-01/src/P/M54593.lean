import P.M56032

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.w367944

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  [Algebra (MvPolynomial (Fin n) k) K]

theorem w452663 (hξ : IsTranscendenceBasis k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) (z : K) :
    IsAlgebraic (MvPolynomial (Fin n) k) z := by
  obtain ⟨p, hp0, hpz⟩ := hξ.isAlgebraic.isAlgebraic z
  let e := hξ.1.aevalEquiv
  have he : (algebraMap (MvPolynomial (Fin n) k) K).comp e.symm.toRingEquiv.toRingHom =
      algebraMap (Algebra.adjoin k (Set.range ξ)) K := by
    ext s
    simp only [RingHom.coe_comp, Function.comp_apply, hφ]
    have h1 := hξ.1.algebraMap_aevalEquiv (e.symm s)
    change aeval ξ (e.symm s) = _
    rw [← h1]
    change algebraMap (Algebra.adjoin k (Set.range ξ)) K (e (e.symm s)) = _
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨p.map e.symm.toRingEquiv.toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, he, ← Polynomial.aeval_def, hpz]

theorem w968625 (hξ : IsTranscendenceBasis k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) (Y : v827334 k K) :
    ∃ h : MvPolynomial (Fin n) k, h ≠ 0 ∧
      ∀ b, IsIntegral (MvPolynomial (Fin n) k)
        (algebraMap (MvPolynomial (Fin n) k) K h * Y.x b) := by
  classical
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) k) K := ⟨w452663 hξ hφ⟩
  obtain ⟨h, w767044, hh⟩ := Algebra.IsAlgebraic.exists_integral_multiples (MvPolynomial (Fin n) k)
    (Finset.univ.image Y.x)
  exact ⟨h, w767044, fun b => by
    simpa [Algebra.smul_def] using hh (Y.x b) (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin n) k) F]
  [IsFractionRing (MvPolynomial (Fin n) k) F] [Algebra F K]
  [IsScalarTower (MvPolynomial (Fin n) k) F K]

theorem w760385 (hξ : IsTranscendenceBasis k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) (Y : v827334 k K) :
    FiniteDimensional F K := by
  have hint : ∀ z ∈ Set.range Y.x, IsIntegral F z := by
    rintro _ ⟨b, rfl⟩
    exact ((w452663 hξ hφ (Y.x b)).extendScalars
      (IsFractionRing.injective (MvPolynomial (Fin n) k) F)).isIntegral
  have hfin := IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin F (Set.range Y.x) = ⊤ := by
    let L := IntermediateField.adjoin F (Set.range Y.x)
    let L' : IntermediateField k K := L.toSubfield.toIntermediateField fun c => by
      have : algebraMap k K c = algebraMap F K (algebraMap (MvPolynomial (Fin n) k) F (C c)) := by
        rw [← IsScalarTower.algebraMap_apply, hφ, aeval_C]
      rw [this]
      exact L.algebraMap_mem _
    have hle : IntermediateField.adjoin k (Set.range Y.x) ≤ L' :=
      IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.subset_adjoin F _ hz
    rw [Y.w501751] at hle
    exact eq_top_iff.2 fun z _ => hle (IntermediateField.mem_top (x := z))
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := F) (E := K)).toLinearEquiv.finiteDimensional

end w439130.w772194.w367944
