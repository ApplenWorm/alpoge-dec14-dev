import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem w550050 : w535047 := by
  intro w537204 E _ _ C m t t' hm ht ht'
  have hf : w199692 E C.field := (w537204.w395860 E C).1
  have hsep := w537204.w346957 E C.field hf.1
  have w330883 : ∀ u : C.field, Transcendental E u → w903725 E u := by
    intro u hu
    have : FiniteDimensional E⟮u⟯ C.field := hsep.1 u hu
    exact ⟨hu, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  obtain ⟨d, hd⟩ := (hsep.2.2 t' (w330883 t' ht')).2 (D E C.field t)
  have w579870 : d ≠ 0 := by
    rintro rfl
    have w254759 := (hsep.2.2 t (w330883 t ht)).1
    have : (1 : C.field) = 0 := w254759 (by simp only [one_smul, zero_smul] at hd ⊢; exact hd.symm)
    exact one_ne_zero this
  have w462571 : v440608 E m (D E C.field t) = d ^ m • v440608 E m (D E C.field t') := by
    have h2 := ((w537204.powers E C.field hf.1) t' m (w330883 t' ht')).2 (fun _ => d)
    rw [← hd]
    simpa [v440608, Finset.prod_const] using h2
  refine ⟨d ^ m, pow_ne_zero _ w579870, fun s => ⟨?_, fun σ => ?_⟩⟩
  · rw [w462571, mul_smul]
  · rw [w537204.w144733 E C σ m s t]
    exact w537204.w110899 E C.field hf σ m t' t s d hm ht' hd.symm

end w439130.w893729.Scheme
