import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M50096
import P.M83975

namespace w242173.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem w505266 {F Ω : Type} [Field F] [Countable F] [Field Ω] [IsAlgClosed Ω]
    (i : F →+* ℂ) (e : F →+* Ω) {X : Set Ω} (hX : X.Countable) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (e' : F →+* L) (f : L →+* Ω) (g : L →+* ℂ),
      f.comp e' = e ∧ g.comp e' = i ∧ X ⊆ f.range := by
  exact w977515 i e hX

end w242173.K
