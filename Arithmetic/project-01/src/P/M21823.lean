import P.M91209
import P.M89520

set_option autoImplicit false
namespace w341306

theorem w639202 : w049159 := fun k E J _ _ _ _ _ _ p A _ τ κ _ a b hA h => by
  obtain ⟨q, z, M, X, h1, h2, h3, h4, h5, w911673⟩ := w079599.v044035 k E J (Fin (p + 1)) A (v122109 τ) κ a b hA h
  have ne : ∀ i, (X i : E) ≠ 0 := fun i => by simpa using h1 i
  exact ⟨q, z, ⟨M, fun i => (X i : E) / X 0, div_self (ne 0), fun i => div_ne_zero (ne i) (ne 0), h2⟩, X, h3, h4, fun _ => rfl, fun W _ => h5 W, w911673⟩

end w341306
