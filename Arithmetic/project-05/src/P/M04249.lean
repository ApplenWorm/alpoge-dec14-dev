module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w387988

open Height Module

def w628722 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ d J : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def w491117 (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

def w685676 : Prop := w628722 w491117

def w750875 : Prop := Computable₂ w491117

end w387988
