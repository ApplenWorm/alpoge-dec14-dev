module
public import P.M73354
public import P.M09773
public import P.M89204

@[expose] public section

namespace w439130.V.v992012

open w351061 NumberField Height Module

def w620465 : Prop :=
  ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {z : F | logHeight₁ z ≤ B}.Finite ∧ {z : F | logHeight₁ z ≤ B}.ncard ≤ k

def w854288 : Prop :=
  w481768 → w639475 → w058393 → w921108 → w765406 → w932976 → w610747 →
    w620465 → w620450 → w617629

end w439130.V.v992012
