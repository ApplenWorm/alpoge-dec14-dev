import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M34617
import P.M17225

namespace v790910

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain w217432
variable {K F : w870640}

def w882604 : Prop :=
  ∀ (K : w870640) (X : w589644 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ w300491 X σ), w236420 t u →
    ∃ v : (Fin (dim X) → ℂ) →+ w300491 X τ, w236420 t v

end v790910
