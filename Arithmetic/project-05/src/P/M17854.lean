module
public import P.M34241

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial

def w110967 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < w651094 f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

end w439130.w859866.w451509
