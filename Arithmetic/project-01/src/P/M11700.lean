module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w707955
open Polynomial
open scoped NNReal

def w505262 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L)
  (b : K →+* E) (c : L →+* F) (ψ : E →+* F), w765773 a b c ψ → w765773 b a ψ c

def w287679 : Prop := ∀ (K F₁ F₂ F : Type) [Field K] [Field F₁] [Field F₂] [Field F] [Algebra K F₁]
  [Algebra K F₂] [Algebra K F] (i₁ : F₁ →ₐ[K] F) (i₂ : F₂ →ₐ[K] F) (K₀ : IntermediateField K F₂),
  w765773 (algebraMap K F₂) (algebraMap K F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F) →
  ∀ (n : ℕ) (x : Fin n → F), (∀ j, x j ∈ IntermediateField.adjoin K (Set.range i₁ ∪ i₂ '' (K₀ : Set F₂))) →
    (∀ c : Fin n → K₀, ∑ j, i₂ (c j) * x j = 0 → c = 0) → ∀ f : Fin n → F₂, ∑ j, i₂ (f j) * x j = 0 → f = 0

def w623187 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] [Algebra K L] [Algebra K E]
  [Algebra E F] (c : L →+* F) (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (y : L),
  w765773 (algebraMap K L) (algebraMap K E) c (algebraMap E F) → (∀ x, v (c x) = u x) → w940079 K u y →
    w940079 E v (c y)

end w707955
end w439130.w611278.Dual
