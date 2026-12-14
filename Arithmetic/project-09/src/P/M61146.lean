module
public import P.M53531

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w811930 : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), w693082 x → (∀ i, f.w504043 (x i)) →
      w809933 x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size

end w439130.w165611
