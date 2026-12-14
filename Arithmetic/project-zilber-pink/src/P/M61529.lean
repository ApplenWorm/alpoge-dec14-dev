module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private def w991686 {ι : Type} (φ : ℂ ≃+* ℂ) :
    MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  RingEquiv.ofRingHom (MvPolynomial.map (φ : ℂ →+* ℂ)) (MvPolynomial.map (φ.symm : ℂ →+* ℂ))
    (by ext <;> simp) (by ext <;> simp)

private def w238181 {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ ⧸ I ≃+* MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
  Ideal.quotientEquiv I _ (w991686 φ) (by congr 1)

private lemma w982964 {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ))
    {n : ℕ} (v : Fin n → MvPolynomial ι ℂ ⧸ I) (F : MvPolynomial (Fin n) ℂ) :
    aeval (w238181 φ I ∘ v) F =
      w238181 φ I (aeval v (F.map (φ.symm : ℂ →+* ℂ))) := by
  have key : (aeval (w238181 φ I ∘ v)).toRingHom =
      ((w238181 φ I).toRingHom.comp
        ((aeval v).toRingHom.comp (MvPolynomial.map (φ.symm : ℂ →+* ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp,
        Function.comp_apply, map_C, RingEquiv.toRingHom_eq_coe]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ ⧸ I),
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
          (MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, w238181,
        Ideal.quotientEquiv_mk]
      simp [w991686]
    · intro i
      simp
  exact congrArg (fun f => f F) key

theorem w960393 : w429076 := by
  intro ι _ φ I n ⟨v, w573381⟩
  refine ⟨w238181 φ I ∘ v, ?_⟩
  rw [algebraicIndependent_iff]
  intro F hF
  rw [w982964, map_eq_zero_iff _ (w238181 φ I).injective] at hF
  have h0 := w573381.eq_zero_of_aeval_eq_zero _ hF
  exact MvPolynomial.map_injective _ φ.symm.injective (by simpa using h0)

end w439130.w611278
