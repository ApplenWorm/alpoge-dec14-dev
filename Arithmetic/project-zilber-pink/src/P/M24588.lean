import P.M74626

set_option autoImplicit false
namespace w581521.w167885
def w784578 : Prop := w572055 fun p V {_ R} _ _ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), w686899 p ι → ∃ (q : ℕ) (ω : R'), q.Coprime p ∧ ω ^ q = 1 ∧
  ∀ x x' : R' →+* V, x' ω = x ω → ∀ a, IsAlgebraic ℤ a → x' a = x a
end w581521.w167885
