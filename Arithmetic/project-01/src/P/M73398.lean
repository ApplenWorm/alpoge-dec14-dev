module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w886378

def w656491 : Prop := ∀ [Algebra w687479 ℂ] (A A' : IntermediateField w687479 ℂ) (φ : A ≃ₐ[w687479] A') (ι κ : Type)
  (v : ι → ℂ) (w : κ → ℂ), IsTranscendenceBasis A v → IsTranscendenceBasis A' w → ∀ e : ι ≃ κ,
    ∃ σ : ℂ ≃ₐ[w687479] ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l)

end w886378
end w439130.w611278.Dual
