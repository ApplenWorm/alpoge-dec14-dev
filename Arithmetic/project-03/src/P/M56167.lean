module
public import P.M73398
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w886378

public theorem w943173 : w656491 := by
  intro _ A A' φ ι κ v w w573381 hw e
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v w573381
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let ψ : Algebra.adjoin A (Set.range v) ≃+* Algebra.adjoin A' (Set.range w) :=
    w573381.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.renameEquiv A e).toRingEquiv.trans
      ((MvPolynomial.mapEquiv κ φ.toRingEquiv).trans hw.1.aevalEquiv.toRingEquiv))
  let σ₀ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ ψ
  have w492202 : ∀ x : A, σ₀ x = φ x := by
    intro x
    have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ψ (algebraMap A _ x)
    have h1 : ψ (algebraMap A _ x) = algebraMap A' _ (φ x) := by
      simp only [ψ, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
        AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
        MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq]
      exact hw.1.aevalEquiv.commutes _
    rw [h1] at h
    exact h
  have w346909 : ∀ l, σ₀ (v l) = w (e l) := by
    intro l
    have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ψ ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
    have hX : w573381.1.aevalEquiv.symm ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ = MvPolynomial.X l := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      exact (w573381.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _) |>.symm
    have h1 : (ψ ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : ℂ) = w (e l) := by
      simp only [ψ, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, hX,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X]
      exact (hw.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
    exact h.trans h1
  refine ⟨AlgEquiv.ofRingEquiv (f := σ₀) fun q => ?_, w492202, w346909⟩
  have h := w492202 (algebraMap w687479 A q)
  rw [AlgEquiv.commutes] at h
  exact h

end w886378
end w439130.w611278.Dual
