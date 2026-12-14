module
public import P.M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

def w099053 (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (x : D → ZMod m) : T → ZMod m :=
  fun τ => ∑ j, x j * ρ τ (b j)

end w883580.Field
