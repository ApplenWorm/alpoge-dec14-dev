import P.M91941

set_option autoImplicit false
namespace w258468
open IntermediateField GT

def w363232 : Prop := ∀ n : ℕ, ∀ m ≥ ack 9 (n + 1), ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  w803620.v775441 k K → w909576 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', v703907 D m g ∧ v703907 D m g' ∧ a = g / g'} = ⊤
end w258468
