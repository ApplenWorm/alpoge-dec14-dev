import Mathlib

set_option autoImplicit false
namespace w258468
def w546095 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (s : Fin n → K), IsTranscendenceBasis k s → (⊤ : IntermediateField k K).FG → ∃ (M : ℕ) (x : Fin (M + 1) → K), x 0 = 1 ∧
  IntermediateField.adjoin k (Set.range x) = ⊤ ∧ ∀ b, x b ≠ 0 ∧ Algebra.Smooth k (Algebra.adjoin k (Set.range fun i => x i / x b))
end w258468
