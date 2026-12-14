module
public import P.M10082

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct

theorem w545591 : w615826 := by
  intro hloc A B K ι _ _ _ _ _ _ _ M _ y
  refine ⟨fun c _ ↦ ?_, fun L _ _ _ _ hreg a c ↦ ?_, fun L _ c x e he ↦ ?_⟩
  · exact Algebra.Smooth.of_equiv (hloc A B K ι M y c).choose
  · obtain ⟨f, hf⟩ := hloc A B K ι M y c
    let g : L ⊗[B] w667821 B y c ≃ₐ[B] L ⊗[A] w667821 A y c :=
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm).trans
        (Algebra.TensorProduct.cancelBaseChange A B B L _)
    have w502249 : f.symm ⟨_, w834210 y a c⟩ = (1 : B) ⊗ₜ ⟨_, w834210 y a c⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (hf ⟨_, w834210 y a c⟩).symm
    have hg : g.symm ((1 : L) ⊗ₜ ⟨_, w834210 y a c⟩) =
        (1 : L) ⊗ₜ[B] (⟨_, w834210 y a c⟩ : w667821 B y c) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [g, w502249]
    rw [← hg, ← MulEquivClass.map_nonZeroDivisors g.symm]
    exact Submonoid.mem_map_of_mem _ (hreg a c)
  · obtain ⟨f, -⟩ := hloc A B K ι M y c
    let : Algebra A L := (x.comp (algebraMap A B)).toAlgebra
    let xA : B →ₐ[A] L := { x with commutes' := fun _ ↦ rfl }
    let eA : w667821 A y c →ₐ[A] L := { e with commutes' := he }
    refine ⟨(Algebra.TensorProduct.productMap xA eA).toRingHom.comp f.symm.toRingHom,
      fun b ↦ ?_⟩
    simp [Algebra.TensorProduct.algebraMap_apply, xA, eA]

end w439130.w611278.w141474
