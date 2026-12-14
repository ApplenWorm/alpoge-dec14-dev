import P.M64966

noncomputable section
namespace w439130.w906888
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem w315561 {M E : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M)
    (w573381 : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (w477261 : Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), w477261, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 w573381)
  have hU : w280743 (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := w898935 ψ hψ v b' hb w477261 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]

end w439130.w906888
