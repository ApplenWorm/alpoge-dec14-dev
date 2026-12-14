module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w022137
open NumberField
open scoped NNReal

def w254637 : Prop := w202453 → w506709 → w129274 fun L K F _ _ _ _ _ _ a ψ =>
  ∀ (g : ℕ) (s : w267866) (v : Valuation F ℝ≥0) (T : Fin g → F) (S : Finset F), w399005 s v → v359387 w687479 T →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (a' : L' →+* w687479) (ψ' : K' →+* F),
      w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ w475692 a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧ (S : Set F) ⊆ Set.range ψ' ∧ ∀ x : K', ∃ c : L', v (ψ' x) = s.v (a' c)

end w022137
end w439130.w611278.Dual
