import P.M12807
import P.M68069
import P.M43443
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w985791.w524132
open MvPolynomial Module w955610 w901613
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

def w712033 (E : Subfield L) (z : v954643 L N) : Prop :=
  ∀ (G : v514832 L N) (m : ℕ), G.IsHomogeneous m → (∀ α, G.coeff α ∈ E) → eval z G = 0 → G = 0
def w154657 (Φ : Fin (N + 1) → v514832 L N) (a b : ℕ) (g : v514832 L N) : Prop :=
  ∃ (p : Fin a → Fin (N + 1)) (q : Fin b → Fin (N + 1)), g = (∏ i, Φ (p i)) * ∏ i, X (q i)

end
end w985791.w524132
