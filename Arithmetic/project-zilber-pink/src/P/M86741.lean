import P.M30939

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix
def w683286 : Prop := w632955 fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : w300491 e) b x h k x' h' k' Y,
  P.a ∈ w784683 D p 3 → w535948 a P x h k → w625294 P P' → w196953 P' h' b → w964814 a (Ideal.span {(p : e.W)}) x x' Y → w231902 e.H ⊤ k' →
  w925180 e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ w784683 D p 3 ∧ w929197 (3 * M ^ 2) P.a Q.a ∧ w535948 a Q x' h' k'

end w581521.w380013
