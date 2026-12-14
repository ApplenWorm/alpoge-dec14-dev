import P.M24717

set_option autoImplicit false
noncomputable section
namespace w803620.v893965
open MvPolynomial IntermediateField w848704 GT

def v992012 : Prop := ∀ n : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  v775441 k K → w909576 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    adjoin k {a | ∃ g g', v703907 D m g ∧ v703907 D m g' ∧ a = g / g'} = ⊤
def w805659 : Prop := w096640 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 B Z ∧ ∀ e, ¬ w685947 e Z

end w803620.v893965
