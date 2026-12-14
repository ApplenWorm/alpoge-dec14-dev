module
public import Mathlib
public import P.M43925

@[expose] public section

open NumberField
open scoped BigOperators Classical

noncomputable section

namespace w883580.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

def w778996 (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) : 𝓞 L :=
  ∑ j, y j • ω j

end w883580.Field
