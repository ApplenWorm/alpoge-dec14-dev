module
public import P.M53531

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def v015779 : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), w693082 x →
    w287236 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (w315635 x) - w809933 x) +
      10 * k ^ 2 * w809933 x + C * finrank ℚ F

end w439130.w165611
