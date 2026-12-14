import P.M86741
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix
def w937169 : Prop := w786381 (w185926 := (w399838.Y.v836415 14)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : w300491 e) b x h k x' h' k' Y,
  P.a ∈ w784683 D p 3 → w535948 a P x h k → w625294 P P' → w196953 P' h' b → w964814 a (Ideal.span {(p : e.W)}) x x' Y → w231902 e.H ⊤ k' →
  w925180 e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ w784683 D p 3 ∧ w929197 (3 * M ^ 2) P.a Q.a ∧ w535948 a Q x' h' k'
end w581521.w380013
