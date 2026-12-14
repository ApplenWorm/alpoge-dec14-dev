module
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial

@[expose] public section

namespace w729997

variable {k B C ι σ : Type*} [CommRing k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
  [Algebra B C] [IsScalarTower k B C]

theorem w941212 (f : ι → B) (x : σ → C)
    (hB : (MvPolynomial.aeval f : MvPolynomial ι k →ₐ[k] B).toRingHom.Etale)
    (hC : (MvPolynomial.aeval (Sum.elim (fun i ↦ algebraMap B C (f i)) x) :
      MvPolynomial (ι ⊕ σ) k →ₐ[k] C).toRingHom.Etale) :
    (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.Etale := by
  let : Algebra (MvPolynomial ι k) B :=
    (MvPolynomial.aeval f : MvPolynomial ι k →ₐ[k] B).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial ι k) B := hB
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := MvPolynomial ι k) (S := B)
  have : Algebra.Etale (MvPolynomial σ (MvPolynomial ι k)) (MvPolynomial σ B) :=
    .of_equiv (Algebra.IsPushout.equiv (MvPolynomial ι k) (MvPolynomial σ (MvPolynomial ι k)) B
      (MvPolynomial σ B))
  let e : MvPolynomial σ (MvPolynomial ι k) ≃+* MvPolynomial (ι ⊕ σ) k :=
    ((MvPolynomial.sumAlgEquiv k σ ι).symm.trans
      (MvPolynomial.renameEquiv k (Equiv.sumComm σ ι))).toRingEquiv
  let w038924 : MvPolynomial (ι ⊕ σ) k →+* C :=
    (MvPolynomial.aeval (Sum.elim (fun i ↦ algebraMap B C (f i)) x) :
      MvPolynomial (ι ⊕ σ) k →ₐ[k] C).toRingHom
  have hg : w038924.comp e.toRingHom =
      (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.comp
        (algebraMap (MvPolynomial σ (MvPolynomial ι k)) (MvPolynomial σ B)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have : (MvPolynomial.sumAlgEquiv k σ ι).symm (MvPolynomial.C r) =
          MvPolynomial.rename Sum.inr r := by
        rw [AlgEquiv.symm_apply_eq]
        exact (congrArg (fun φ : MvPolynomial ι k →ₐ[k] _ ↦ φ r)
          (MvPolynomial.sumAlgEquiv_comp_rename_inr k σ ι)).symm
      simp [w038924, e, this, MvPolynomial.aeval_rename, Function.comp_def,
        RingHom.algebraMap_toAlgebra]
      clear this
      induction r using MvPolynomial.induction_on <;>
        simp_all [← IsScalarTower.algebraMap_apply]
    · intro j
      simp [w038924, e, MvPolynomial.sumAlgEquiv_symm_X]
  let : Algebra (MvPolynomial σ (MvPolynomial ι k)) (MvPolynomial (ι ⊕ σ) k) :=
    e.toRingHom.toAlgebra
  let : Algebra (MvPolynomial (ι ⊕ σ) k) C := w038924.toAlgebra
  let : Algebra (MvPolynomial σ (MvPolynomial ι k)) C := (w038924.comp e.toRingHom).toAlgebra
  have : Algebra.Etale (MvPolynomial σ (MvPolynomial ι k)) (MvPolynomial (ι ⊕ σ) k) :=
    RingHom.Etale.of_bijective e.bijective
  have : Algebra.Etale (MvPolynomial (ι ⊕ σ) k) C := hC
  have : IsScalarTower (MvPolynomial σ (MvPolynomial ι k)) (MvPolynomial (ι ⊕ σ) k) C :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale (MvPolynomial σ (MvPolynomial ι k)) C :=
    .comp _ (MvPolynomial (ι ⊕ σ) k) C
  let : Algebra (MvPolynomial σ B) C :=
    (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial σ (MvPolynomial ι k)) (MvPolynomial σ B) C :=
    IsScalarTower.of_algebraMap_eq' hg
  exact Algebra.Etale.of_restrictScalars (MvPolynomial σ (MvPolynomial ι k)) _ _

theorem w657367 [Finite σ] (x : σ → C)
    (h : (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.Etale) :
    Algebra.Smooth B C := by
  have h₁ : (algebraMap B (MvPolynomial σ B)).Smooth :=
    RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  have h₂ := h₁.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp h).2
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at h₂
  exact RingHom.smooth_algebraMap.mp h₂

theorem w255107 (x : σ → C)
    (h : (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.Etale) :
    ∃ b : Module.Basis σ C Ω[C⁄B], ∀ j, b j = KaehlerDifferential.D B C (x j) := by
  let : Algebra (MvPolynomial σ B) C :=
    (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial σ B) C := h
  have : IsScalarTower B (MvPolynomial σ B) C := IsScalarTower.of_algebraMap_eq' <| by
    ext b; simp [RingHom.algebraMap_toAlgebra]
  refine ⟨((KaehlerDifferential.mvPolynomialBasis B σ).baseChange C).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B (MvPolynomial σ B) C), fun j ↦ ?_⟩
  simp [KaehlerDifferential.mvPolynomialBasis_apply, RingHom.algebraMap_toAlgebra]

theorem w398057 {κ : Type*} (t : κ → C) (ht : Ideal.span (Set.range t) = ⊤)
    (w : κ → B) [∀ l, Algebra (Localization.Away (w l)) (Localization.Away (t l))]
    [∀ l, IsScalarTower B (Localization.Away (w l)) (Localization.Away (t l))]
    (h : ∀ l, Algebra.Smooth (Localization.Away (w l)) (Localization.Away (t l))) :
    Algebra.Smooth B C := by
  have hS (l : κ) : Algebra.Smooth B (Localization.Away (t l)) := by
    have : Algebra.Smooth B (Localization.Away (w l)) :=
      ⟨Algebra.FormallySmooth.of_isLocalization (.powers (w l)),
        IsLocalization.Away.finitePresentation (w l)⟩
    exact Algebra.Smooth.comp B (Localization.Away (w l)) (Localization.Away (t l))
  have : Algebra.FinitePresentation B C :=
    Algebra.FinitePresentation.of_span_eq_top_target _ ht <| by
      rintro _ ⟨l, rfl⟩
      exact (hS l).finitePresentation
  refine ⟨?_, this⟩
  rw [← Algebra.smoothLocus_eq_univ_iff, ← Set.univ_subset_iff, ← TopologicalSpace.Opens.coe_top,
    ← PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mpr ht]
  simp only [TopologicalSpace.Opens.coe_iSup, Set.iUnion_subset_iff,
    Algebra.basicOpen_subset_smoothLocus_iff]
  rintro _ ⟨l, rfl⟩
  exact (hS l).formallySmooth

end w729997
